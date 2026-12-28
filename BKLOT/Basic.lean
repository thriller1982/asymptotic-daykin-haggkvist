/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

-- Extracted shared definitions for the 4.37 port.
@[expose] public section
open SimpleGraph Finset
namespace ABLP
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges of `G` with both endpoints in the vertex set `t`. -/
def edgesIn (G : SimpleGraph V) [DecidableRel G.Adj] (t : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ t

/-- A fractional triangle decomposition of `G`: nonnegative weights on the triangles such that
the triangles through each edge have total weight one. -/
def IsFracTriangleDecomp (G : SimpleGraph V) [DecidableRel G.Adj] (w : Finset V → ℝ) : Prop :=
  (∀ t, 0 ≤ w t) ∧ ∀ e ∈ G.edgeFinset, ∑ t ∈ G.cliqueFinset 3 with e ∈ edgesIn G t, w t = 1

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

end ABLP
