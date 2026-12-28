/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

-- Adapted for the sharp endpoints by Qingyong Liu with OpenAI Codex.
public import Mathlib
import Bridge
import BKLOT.Latin

@[expose] public section
open SimpleGraph Finset

namespace Daykin

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges of `G` with both endpoints in the vertex set `t`. -/
def edgesIn (G : SimpleGraph V) [DecidableRel G.Adj] (t : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ t

/-- `G` is tripartite with parts `part ⁻¹' {i}`. -/
def IsTripartite (G : SimpleGraph V) (part : V → Fin 3) : Prop :=
  ∀ u v, G.Adj u v → part u ≠ part v

/-- The number of neighbours of `v` in part `i`. -/
def degTo (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin 3) (v : V) (i : Fin 3) : ℕ :=
  #{u | G.Adj v u ∧ part u = i}

/-- `K₃`-divisibility of a tripartite graph: every vertex has as many neighbours in each of the
other two parts. -/
def IsK3Divisible (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin 3) : Prop :=
  ∀ v, degTo G part v (part v + 1) = degTo G part v (part v - 1)

/-- A triangle decomposition of `G`: triangles of `G`, pairwise sharing at most one vertex,
whose edges cover every edge of `G`. -/
def IsTriangleDecomp (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset (Finset V)) : Prop :=
  D ⊆ G.cliqueFinset 3 ∧ (∀ s ∈ D, ∀ t ∈ D, s ≠ t → #(s ∩ t) ≤ 1) ∧
    ∀ e ∈ G.edgeFinset, ∃ t ∈ D, e ∈ edgesIn G t

/-- `G` is a `K₃`-divisible tripartite graph with parts of size `n` and minimum partite degree at
least `δ n`. -/
def IsDenseDivisible (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin 3) (n : ℕ)
    (δ : ℝ) : Prop :=
  IsTripartite G part ∧ IsK3Divisible G part ∧ (∀ i, #{v | part v = i} = n) ∧
    ∀ v (i : Fin 3), i ≠ part v → δ * n ≤ (#{u | part u = i ∧ G.Adj v u} : ℝ)

/-- The conclusion of Corollary 1.6 with threshold `δ`: for every `ε > 0`, every large
`K₃`-divisible tripartite graph with parts of size `n` and minimum partite degree at least
`(δ + ε) n` has a triangle decomposition. -/
def Cor16 (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (part : W → Fin 3) (n : ℕ), n₀ ≤ n →
    IsDenseDivisible G part n (δ + ε) → ∃ D, IsTriangleDecomp G D

section Latin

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

end Latin

/-- Partial Latin squares with usage below `γ` can be completed: for every `ε > 0` and all large
`n`, every partial Latin square of order `n` with usage at most `(γ - ε) n` extends to a Latin
square. -/
def LatinCompletable (γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ L : Fin n → Fin n → Option (Fin n),
    IsPartialLatin L → UsageLE L ((γ - ε) * n) →
      ∃ T : Fin n → Fin n → Fin n, IsLatin T ∧ ∀ r c s, L r c = some s → T r c = s

/-- For fixed positive slack above 3/4, every sufficiently large balanced,
triangle-divisible tripartite graph has an integral triangle decomposition. -/
theorem integral : Cor16 (3/4) := by
  exact BKLOT.cor16_of_fracThresholdLE sharp le_rfl

/-- The asymptotic Daykin–Häggkvist conjecture with fixed positive slack below 1/4. -/
theorem asymptotic_daykin_haggkvist : LatinCompletable (1/4) := by
  have h := BKLOT.latinCompletable_of_cor16 (δ := 3/4) integral
  rw [show (1 : ℝ) - 3/4 = 1/4 by norm_num] at h
  exact h

end Daykin
