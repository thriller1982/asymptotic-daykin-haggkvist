/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module
-- Port: omit the application of the weaker numerical threshold.

public import BKLOT.Thm11

/-!
# Completion of partial Latin squares (Barber–Kühn–Lo–Osthus–Taylor, Theorem 1.4 for `r = 3`)

A partial Latin square of order `n` is `L : Fin n → Fin n → Option (Fin n)` with no symbol twice in a
row or a column (`IsPartialLatin`); a Latin square is `T : Fin n → Fin n → Fin n` with no repetition
in rows and columns (`IsLatin`). `UsageLE L k` says that every row and every column has at most `k`
filled cells and every symbol is used at most `k` times.

Following §3.2 of the article, `L` gives the tripartite graph on rows, columns and symbols obtained
from `K_{n,n,n}` by deleting the triangle `{r, c, s}` of every filled cell `(r, c) ↦ s`
(`LatinGraph.graph`). It is `K₃`-divisible, and its minimum partite degree is `n` minus the largest
usage. A triangle decomposition of it fills every empty cell, and the result is a Latin square
completing `L` (`latinCompletable_of_cor16`). With Corollary 1.6 this gives the completion of partial
Latin squares with usage at most `(1 - δ - ε) n` above the fractional threshold `δ ≥ 3/4`, and with
the bound of Allsop, Bowtell, Lesgourgues and Petrova the unconditional completion for usage at most
`(0.231 + 1/20000 - ε) n` (`latinCompletable_ablp`).
-/

@[expose] public section

open SimpleGraph Finset ABLP

namespace BKLOT

section Defs

variable {n : ℕ}

/-- A partial Latin square of order `n`: `L r c = some s` places the symbol `s` in the cell
`(r, c)`, and no symbol occurs twice in a row or in a column. -/
def IsPartialLatin (L : Fin n → Fin n → Option (Fin n)) : Prop :=
  (∀ r c c' s, L r c = some s → L r c' = some s → c = c') ∧
    ∀ r r' c s, L r c = some s → L r' c = some s → r = r'

/-- A Latin square of order `n`: no symbol occurs twice in a row or in a column. -/
def IsLatin (T : Fin n → Fin n → Fin n) : Prop :=
  (∀ r c c', T r c = T r c' → c = c') ∧ ∀ r r' c, T r c = T r' c → r = r'

/-- Every row and every column of `L` has at most `k` filled cells, and every symbol is used at
most `k` times. -/
def UsageLE (L : Fin n → Fin n → Option (Fin n)) (k : ℝ) : Prop :=
  (∀ r, (#{c | (L r c).isSome} : ℝ) ≤ k) ∧ (∀ c, (#{r | (L r c).isSome} : ℝ) ≤ k) ∧
    ∀ s, (#{p : Fin n × Fin n | L p.1 p.2 = some s} : ℝ) ≤ k

end Defs

/-- Partial Latin squares with usage below `γ` can be completed: for every `ε > 0` and all large
`n`, every partial Latin square of order `n` with usage at most `(γ - ε) n` extends to a Latin
square. -/
def LatinCompletable (γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ L : Fin n → Fin n → Option (Fin n),
    IsPartialLatin L → UsageLE L ((γ - ε) * n) →
      ∃ T : Fin n → Fin n → Fin n, IsLatin T ∧ ∀ r c s, L r c = some s → T r c = s

namespace LatinGraph

variable {n : ℕ} (L : Fin n → Fin n → Option (Fin n))

/-- The pair `{x, y}` of rows, columns or symbols is used by a filled cell. -/
def used (x y : Fin 3 × Fin n) : Prop :=
  (x.1 = 0 ∧ y.1 = 1 ∧ (L x.2 y.2).isSome) ∨ (x.1 = 1 ∧ y.1 = 0 ∧ (L y.2 x.2).isSome) ∨
    (x.1 = 0 ∧ y.1 = 2 ∧ ∃ c, L x.2 c = some y.2) ∨
    (x.1 = 2 ∧ y.1 = 0 ∧ ∃ c, L y.2 c = some x.2) ∨
    (x.1 = 1 ∧ y.1 = 2 ∧ ∃ r, L r x.2 = some y.2) ∨
    (x.1 = 2 ∧ y.1 = 1 ∧ ∃ r, L r y.2 = some x.2)

lemma used_symm {x y : Fin 3 × Fin n} (h : used L x y) : used L y x := by
  unfold used at *
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
  · exact Or.inl ⟨h2, h1, h3⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1, h3⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))))

noncomputable instance (x y : Fin 3 × Fin n) : Decidable (used L x y) := Classical.dec _

/-- `K_{n,n,n}` on rows (part `0`), columns (part `1`) and symbols (part `2`), minus the triangles
of the filled cells. -/
def graph : SimpleGraph (Fin 3 × Fin n) where
  Adj x y := x.1 ≠ y.1 ∧ ¬ used L x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hu => h.2 (used_symm L hu)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

noncomputable instance : DecidableRel (graph L).Adj := Classical.decRel _

lemma graph_adj {x y : Fin 3 × Fin n} : (graph L).Adj x y ↔ x.1 ≠ y.1 ∧ ¬ used L x y := Iff.rfl

/-! ### Counting -/

lemma card_filter_fst (P : Fin 3 × Fin n → Prop) [DecidablePred P] (j : Fin 3) :
    #{u | P u ∧ u.1 = j} = #{b | P (j, b)} := by
  refine Finset.card_bij (fun u _ => u.2) ?_ ?_ ?_
  · rintro ⟨i, b⟩ hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    obtain ⟨h1, rfl⟩ := hu
    exact h1
  · rintro ⟨i, b⟩ hu ⟨i', b'⟩ hv h
    simp only [mem_filter, mem_univ, true_and] at hu hv
    simp only at h
    rw [hu.2, hv.2, h]
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    exact ⟨(j, b), by simpa using hb, rfl⟩

lemma card_filter_fst' (P : Fin 3 × Fin n → Prop) [DecidablePred P] (j : Fin 3) :
    #{u | u.1 = j ∧ P u} = #{b | P (j, b)} := by
  rw [← card_filter_fst P j]
  congr 1; ext u; simp [and_comm]

lemma card_part (j : Fin 3) : #{u : Fin 3 × Fin n | u.1 = j} = n := by
  have h := card_filter_fst (fun _ : Fin 3 × Fin n => True) j
  simp only [true_and] at h
  rw [h]
  simp

lemma card_not (P : Fin n → Prop) [DecidablePred P] : #{b | ¬ P b} = n - #{b | P b} := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun b => P b)
  have hn : #(univ : Finset (Fin n)) = n := by simp
  rw [hn] at h
  omega

variable {L}

/-- The cells filled in a row carry distinct symbols. -/
lemma card_row (hL : IsPartialLatin L) (a : Fin n) :
    #{c | (L a c).isSome} = #{s | ∃ c, L a c = some s} := by
  apply Finset.card_bij (fun c hc => (L a c).get (by simpa using hc))
  · intro c hc; simp
  · intro c₁ h₁ c₂ h₂ h
    apply hL.1 a c₁ c₂ ((L a c₁).get (by simpa using h₁)) (by simp) (by rw [h]; simp)
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    obtain ⟨c, hc⟩ := hs
    exact ⟨c, by simp [hc], by simp [hc]⟩

/-- The cells filled in a column carry distinct symbols. -/
lemma card_col (hL : IsPartialLatin L) (a : Fin n) :
    #{r | (L r a).isSome} = #{s | ∃ r, L r a = some s} := by
  apply Finset.card_bij (fun r hr => (L r a).get (by simpa using hr))
  · intro r hr; simp
  · intro r₁ h₁ r₂ h₂ h
    apply hL.2 r₁ r₂ a ((L r₁ a).get (by simpa using h₁)) (by simp) (by rw [h]; simp)
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    obtain ⟨r, hr⟩ := hs
    exact ⟨r, by simp [hr], by simp [hr]⟩

/-- A symbol occurs at most once in each row. -/
lemma card_occ_rows (hL : IsPartialLatin L) (s : Fin n) :
    #{p : Fin n × Fin n | L p.1 p.2 = some s} = #{r | ∃ c, L r c = some s} := by
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨p.2, hp⟩
  · intro p₁ h₁ p₂ h₂ h
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    have h₂' : L p₁.1 p₂.2 = some s := h ▸ h₂
    exact Prod.ext h (hL.1 p₁.1 p₁.2 p₂.2 s h₁ h₂')
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    obtain ⟨c, hc⟩ := hr
    exact ⟨(r, c), by simpa using hc, rfl⟩

/-- A symbol occurs at most once in each column. -/
lemma card_occ_cols (hL : IsPartialLatin L) (s : Fin n) :
    #{p : Fin n × Fin n | L p.1 p.2 = some s} = #{c | ∃ r, L r c = some s} := by
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨p.1, hp⟩
  · intro p₁ h₁ p₂ h₂ h
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    have h₂' : L p₂.1 p₁.2 = some s := h ▸ h₂
    exact Prod.ext (hL.2 p₁.1 p₂.1 p₁.2 s h₁ h₂') h
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    obtain ⟨r, hr⟩ := hc
    exact ⟨(r, c), by simpa using hr, rfl⟩

variable (L)

/-- The neighbours of `(i, a)` in another part `j` are the vertices of `j` not used with it. -/
lemma card_nbrs (i j : Fin 3) (hij : i ≠ j) (a : Fin n) :
    #{u | (graph L).Adj (i, a) u ∧ u.1 = j} = n - #{b | used L (i, a) (j, b)} := by
  rw [card_filter_fst (fun u => (graph L).Adj (i, a) u) j, ← card_not]
  congr 1; ext b; simp [graph_adj, hij]

lemma card_nbrs' (i j : Fin 3) (hij : i ≠ j) (a : Fin n) :
    #{u | u.1 = j ∧ (graph L).Adj (i, a) u} = n - #{b | used L (i, a) (j, b)} := by
  rw [← card_nbrs L i j hij a]
  congr 1; ext u; simp [and_comm]

/-! The six kinds of used pairs. -/

lemma used_01 (a b : Fin n) : used L (0, a) (1, b) ↔ (L a b).isSome := by simp [used]
lemma used_02 (a b : Fin n) : used L (0, a) (2, b) ↔ ∃ c, L a c = some b := by simp [used]
lemma used_10 (a b : Fin n) : used L (1, a) (0, b) ↔ (L b a).isSome := by simp [used]
lemma used_12 (a b : Fin n) : used L (1, a) (2, b) ↔ ∃ r, L r a = some b := by simp [used]
lemma used_20 (a b : Fin n) : used L (2, a) (0, b) ↔ ∃ c, L b c = some a := by simp [used]
lemma used_21 (a b : Fin n) : used L (2, a) (1, b) ↔ ∃ r, L r b = some a := by simp [used]

variable {L}

/-- The number of used partners of `(i, a)` in part `j ≠ i` is a row, column or symbol usage. -/
lemma card_used_le (hL : IsPartialLatin L) {k : ℝ} (hU : UsageLE L k) (i j : Fin 3) (hij : i ≠ j)
    (a : Fin n) : (#{b | used L (i, a) (j, b)} : ℝ) ≤ k := by
  obtain ⟨hr, hc, hs⟩ := hU
  fin_cases i <;> fin_cases j <;> simp at hij
  · simp only [Fin.zero_eta, Fin.mk_one, used_01]; exact hr a
  · simp only [Fin.zero_eta, Fin.reduceFinMk, used_02]; rw [← card_row hL]; exact hr a
  · simp only [Fin.mk_one, Fin.zero_eta, used_10]; exact hc a
  · simp only [Fin.mk_one, Fin.reduceFinMk, used_12]; rw [← card_col hL]; exact hc a
  · simp only [Fin.reduceFinMk, Fin.zero_eta, used_20]; rw [← card_occ_rows hL]; exact hs a
  · simp only [Fin.reduceFinMk, Fin.mk_one, used_21]; rw [← card_occ_cols hL]; exact hs a

lemma isK3Divisible (hL : IsPartialLatin L) : IsK3Divisible (graph L) Prod.fst := by
  rintro ⟨i, a⟩
  simp only [degTo]
  have h1 : i + 1 ≠ i := by fin_cases i <;> decide
  have h2 : i - 1 ≠ i := by fin_cases i <;> decide
  rw [card_nbrs L i (i + 1) h1.symm a, card_nbrs L i (i - 1) h2.symm a]
  congr 1
  fin_cases i
  · simp only [Fin.zero_eta, zero_add, zero_sub]
    show #{b | used L (0, a) (1, b)} = #{b | used L (0, a) (2, b)}
    simp only [used_01, used_02]; exact card_row hL a
  · show #{b | used L (1, a) (2, b)} = #{b | used L (1, a) (0, b)}
    simp only [used_12, used_10]; exact (card_col hL a).symm
  · show #{b | used L (2, a) (0, b)} = #{b | used L (2, a) (1, b)}
    simp only [used_20, used_21]; rw [← card_occ_rows hL, ← card_occ_cols hL]

/-- The graph of a partial Latin square with usage at most `(1 - δ - ε) n` is `K₃`-divisible,
tripartite, with parts of size `n` and minimum partite degree at least `(δ + ε) n`. -/
lemma isDenseDivisible (hL : IsPartialLatin L) {δ ε : ℝ} (hU : UsageLE L ((1 - δ - ε) * n)) :
    IsDenseDivisible (graph L) Prod.fst n (δ + ε) := by
  refine ⟨fun u v h => h.1, isK3Divisible hL, card_part, ?_⟩
  rintro ⟨i, a⟩ j hj
  rw [card_nbrs' L i j (Ne.symm hj) a]
  have hle := card_used_le hL hU i j (Ne.symm hj) a
  have hn : #{b | used L (i, a) (j, b)} ≤ n := by
    calc #{b | used L (i, a) (j, b)} ≤ #(univ : Finset (Fin n)) := card_le_univ _
      _ = n := by simp
  rw [Nat.cast_sub hn]
  linarith

/-! ### Reading a completion from a triangle decomposition -/

/-- A triangle containing the row `r` and the column `c` is `{r, c, s}` for a symbol `s`. -/
lemma eq_triple {t : Finset (Fin 3 × Fin n)} (ht : t ∈ (graph L).cliqueFinset 3) {r c : Fin n}
    (hr : ((0 : Fin 3), r) ∈ t) (hc : ((1 : Fin 3), c) ∈ t) :
    ∃ s, t = {(0, r), (1, c), (2, s)} := by
  rw [mem_cliqueFinset_iff, is3Clique_iff] at ht
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := ht
  -- the three vertices lie in three different parts
  have parts : ∀ p ∈ ({x, y, z} : Finset (Fin 3 × Fin n)),
      ∀ q ∈ ({x, y, z} : Finset (Fin 3 × Fin n)), p ≠ q → p.1 ≠ q.1 := by
    intro p hp q hq hpq
    simp only [mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hpq
      | exact hxy.1 | exact hxz.1 | exact hyz.1
      | exact hxy.1.symm | exact hxz.1.symm | exact hyz.1.symm
  -- the vertex in part 2
  have hex : ∃ w ∈ ({x, y, z} : Finset (Fin 3 × Fin n)), w.1 = 2 := by
    by_contra hcon
    push Not at hcon
    have hmap : ∀ p ∈ ({x, y, z} : Finset (Fin 3 × Fin n)), p.1 ∈ ({0, 1} : Finset (Fin 3)) := by
      intro p hp
      have := hcon p hp
      obtain ⟨i, b⟩ := p
      fin_cases i <;> simp_all
    have hinj : Set.InjOn Prod.fst (({x, y, z} : Finset (Fin 3 × Fin n)) : Set _) :=
      fun p hp q hq h => by_contra fun hpq => parts p hp q hq hpq h
    have := card_le_card_of_injOn Prod.fst hmap hinj
    rw [card_insert_of_notMem (by simp [hxy.ne, hxz.ne]),
      card_insert_of_notMem (by simp [hyz.ne]), card_singleton] at this
    simp at this
  obtain ⟨w, hw, hw2⟩ := hex
  refine ⟨w.2, ?_⟩
  have hw' : w = (2, w.2) := Prod.ext hw2 rfl
  have h3 : ({x, y, z} : Finset (Fin 3 × Fin n)).card = 3 := by
    rw [card_insert_of_notMem (by simp [hxy.ne, hxz.ne]),
      card_insert_of_notMem (by simp [hyz.ne]), card_singleton]
  symm
  apply eq_of_subset_of_card_le
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact hr
    · exact hc
    · rw [← hw']; exact hw
  · rw [h3]
    rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_singleton]

variable {D : Finset (Finset (Fin 3 × Fin n))}

/-- Every empty cell lies in a triangle of the decomposition. -/
lemma exists_triple (hD : IsTriangleDecomp (graph L) D) {r c : Fin n} (hrc : L r c = none) :
    ∃ s, ({(0, r), (1, c), (2, s)} : Finset (Fin 3 × Fin n)) ∈ D := by
  have hadj : (graph L).Adj (0, r) (1, c) := by
    refine ⟨by simp, ?_⟩
    rw [used_01, hrc]; simp
  obtain ⟨t, htD, hte⟩ := hD.2.2 s((0, r), (1, c)) (by simpa using hadj)
  have hmem := (mem_filter.1 hte).2
  obtain ⟨s, rfl⟩ := eq_triple (hD.1 htD) (hmem _ (Sym2.mem_mk_left _ _))
    (hmem _ (Sym2.mem_mk_right _ _))
  exact ⟨s, htD⟩

lemma two_le_card_inter {a b : Fin 3 × Fin n} (hab : a ≠ b) {t t' : Finset (Fin 3 × Fin n)}
    (ha : a ∈ t) (hb : b ∈ t) (ha' : a ∈ t') (hb' : b ∈ t') : 2 ≤ #(t ∩ t') := by
  have : ({a, b} : Finset _) ⊆ t ∩ t' := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp_all
  calc 2 = #({a, b} : Finset (Fin 3 × Fin n)) := (card_pair hab).symm
    _ ≤ #(t ∩ t') := card_le_card this

open Classical in
/-- The completion read from the decomposition. -/
noncomputable def fill (L : Fin n → Fin n → Option (Fin n)) (D : Finset (Finset (Fin 3 × Fin n))) (r c : Fin n) : Fin n :=
  if h : ∃ s, L r c = some s then h.choose
  else if h' : ∃ s, ({(0, r), (1, c), (2, s)} : Finset (Fin 3 × Fin n)) ∈ D then h'.choose else r

lemma fill_spec (hD : IsTriangleDecomp (graph L) D) (r c : Fin n) :
    L r c = some (fill L D r c) ∨
      (L r c = none ∧ ({(0, r), (1, c), (2, fill L D r c)} : Finset (Fin 3 × Fin n)) ∈ D) := by
  unfold fill
  by_cases h : ∃ s, L r c = some s
  · rw [dif_pos h]; exact Or.inl h.choose_spec
  · rw [dif_neg h]
    have hnone : L r c = none := by
      cases hrc : L r c with
      | none => rfl
      | some s => exact absurd ⟨s, hrc⟩ h
    have h' := exists_triple hD hnone
    rw [dif_pos h']
    exact Or.inr ⟨hnone, h'.choose_spec⟩

lemma fill_eq (r c s : Fin n) (h : L r c = some s) : fill L D r c = s := by
  have hex : ∃ s, L r c = some s := ⟨s, h⟩
  unfold fill
  rw [dif_pos hex]
  exact Option.some_inj.1 (hex.choose_spec.symm.trans h)

lemma triple_adj (hD : IsTriangleDecomp (graph L) D) {r c s : Fin n}
    (h : ({(0, r), (1, c), (2, s)} : Finset (Fin 3 × Fin n)) ∈ D) :
    (graph L).Adj (0, r) (2, s) ∧ (graph L).Adj (1, c) (2, s) := by
  have hcl := hD.1 h
  rw [mem_cliqueFinset_iff] at hcl
  exact ⟨hcl.1 (by simp) (by simp) (by simp), hcl.1 (by simp) (by simp) (by simp)⟩

lemma isLatin_fill (hL : IsPartialLatin L) (hD : IsTriangleDecomp (graph L) D) :
    IsLatin (fill L D) := by
  constructor
  · intro r c c' h
    by_contra hcc
    have s1 := fill_spec hD r c
    have s2 := fill_spec hD r c'
    rw [← h] at s2
    generalize fill L D r c = s at s1 s2
    rcases s1 with h1 | ⟨h1n, h1⟩ <;> rcases s2 with h2 | ⟨h2n, h2⟩
    · exact hcc (hL.1 r c c' _ h1 h2)
    · exact (triple_adj hD h2).1.2 (by rw [used_02]; exact ⟨c, h1⟩)
    · exact (triple_adj hD h1).1.2 (by rw [used_02]; exact ⟨c', h2⟩)
    · have hne : ({(0, r), (1, c), (2, s)} : Finset (Fin 3 × Fin n)) ≠ {(0, r), (1, c'), (2, s)} := by
        intro he
        have : ((1 : Fin 3), c) ∈ ({(0, r), (1, c'), (2, s)} : Finset (Fin 3 × Fin n)) :=
          he ▸ by simp
        simp at this
        exact hcc this
      have := hD.2.1 _ h1 _ h2 hne
      have h2le := two_le_card_inter (a := ((0 : Fin 3), r)) (b := ((2 : Fin 3), s))
        (by simp) (t := {(0, r), (1, c), (2, s)}) (t' := {(0, r), (1, c'), (2, s)})
        (by simp) (by simp) (by simp) (by simp)
      omega
  · intro r r' c h
    by_contra hrr
    have s1 := fill_spec hD r c
    have s2 := fill_spec hD r' c
    rw [← h] at s2
    generalize fill L D r c = s at s1 s2
    rcases s1 with h1 | ⟨h1n, h1⟩ <;> rcases s2 with h2 | ⟨h2n, h2⟩
    · exact hrr (hL.2 r r' c _ h1 h2)
    · exact (triple_adj hD h2).2.2 (by rw [used_12]; exact ⟨r, h1⟩)
    · exact (triple_adj hD h1).2.2 (by rw [used_12]; exact ⟨r', h2⟩)
    · have hne : ({(0, r), (1, c), (2, s)} : Finset (Fin 3 × Fin n)) ≠ {(0, r'), (1, c), (2, s)} := by
        intro he
        have : ((0 : Fin 3), r) ∈ ({(0, r'), (1, c), (2, s)} : Finset (Fin 3 × Fin n)) :=
          he ▸ by simp
        simp at this
        exact hrr this
      have := hD.2.1 _ h1 _ h2 hne
      have h2le := two_le_card_inter (a := ((1 : Fin 3), c)) (b := ((2 : Fin 3), s))
        (by simp) (t := {(0, r), (1, c), (2, s)}) (t' := {(0, r'), (1, c), (2, s)})
        (by simp) (by simp) (by simp) (by simp)
      omega

end LatinGraph

open LatinGraph in
/-- **Theorem 1.4 / Corollary 3.2 for `r = 3`** (Barber–Kühn–Lo–Osthus–Taylor): Corollary 1.6 with
threshold `δ` gives the completion of partial Latin squares with usage below `1 - δ`. -/
theorem latinCompletable_of_cor16 {δ : ℝ} (h : Cor16 δ) : LatinCompletable (1 - δ) := by
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := h ε hε
  refine ⟨n₀, fun n hn L hL hU => ?_⟩
  have hU' : UsageLE L ((1 - δ - ε) * n) := by simpa [sub_sub] using hU
  obtain ⟨D, hD⟩ := hn₀ (Fin 3 × Fin n) (graph L) Prod.fst n hn (isDenseDivisible hL hU')
  exact ⟨fill L D, isLatin_fill hL hD, fun r c s hrc => fill_eq r c s hrc⟩

/-- Completion of partial Latin squares above the fractional threshold `δ ≥ 3/4`. -/
theorem latinCompletable_of_fracThresholdLE {δ : ℝ} (hfrac : FracThresholdLE δ)
    (hδ : 3 / 4 ≤ δ) : LatinCompletable (1 - δ) :=
  latinCompletable_of_cor16 (cor16_of_fracThresholdLE hfrac hδ)

end BKLOT
