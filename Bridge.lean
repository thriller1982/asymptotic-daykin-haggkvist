module

public import BKLOT.Statement
import Endpoint

/-!
Transport the sharp tripartite theorem to the hypotheses of BKLOT.
The pushforward uses a sum, so no arbitrary enumeration of an unordered
triangle enters its weight. We only need to classify the edges.
-/
open Finset SimpleGraph ABLP
namespace Daykin

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (part : V → Fin 3) {n : ℕ}

omit [DecidableEq V] in
private lemma row_count (v : V) (i : Fin 3) (u : Fin n → V)
    (inj : Function.Injective u) (hi : ∀ a, part (u a) = i)
    (onto : ∀ x, part x = i → ∃ a, u a = x) :
    (∑ a, if G.Adj v (u a) then 1 else 0 : ℕ) = degTo G part v i := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  apply card_bij (fun a _ => u a)
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2, hi a⟩
  · exact fun _ _ _ _ h => inj h
  · intro x hx
    obtain ⟨h, hx'⟩ := (mem_filter.mp hx).2
    obtain ⟨a, rfl⟩ := onto x hx'
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

private lemma spread (A B C : Fin n → V) (w : Fin n → Fin n → Fin n → ℝ)
    (pos : ∀ a b c, 0 ≤ w a b c)
    (supp : ∀ a b c, w a b c ≠ 0 →
      G.Adj (A a) (B b) ∧ G.Adj (A a) (C c) ∧ G.Adj (B b) (C c))
    (loads : ∀ x y, G.Adj x y →
      (∑ a, ∑ b, ∑ c, if x ∈ ({A a,B b,C c} : Finset V) ∧ y ∈ ({A a,B b,C c} : Finset V)
                       then w a b c else 0) = 1) :
    ∃ f, IsFracTriangleDecomp G f := by
  let T (a b c : Fin n) : Finset V := {A a, B b, C c}
  refine ⟨fun t => ∑ a, ∑ b, ∑ c, if T a b c = t then w a b c else 0, ?_, ?_⟩
  · intro t
    exact sum_nonneg fun a _ => sum_nonneg fun b _ => sum_nonneg fun c _ =>
      ite_nonneg (pos a b c) le_rfl
  intro e he
  induction e using Sym2.ind with
  | _ x y =>
    have adj : G.Adj x y := by simpa only [mem_edgeFinset, mem_edgeSet] using he
    refine Eq.trans ?_ (loads x y adj)
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun c _ => ?_
    by_cases h : w a b c = 0
    · simp [h]
    obtain ⟨hab,hac,hbc⟩ := supp a b c h
    have ht : T a b c ∈ G.cliqueFinset 3 := by
      rw [mem_cliqueFinset_iff, is3Clique_iff]
      exact ⟨_,_,_,hab,hac,hbc,rfl⟩
    have hit : s(x,y) ∈ edgesIn G (T a b c) ↔ x ∈ T a b c ∧ y ∈ T a b c := by
      rw [edgesIn, mem_filter, and_iff_right he]
      constructor
      · exact fun p => ⟨p x (Sym2.mem_mk_left _ _), p y (Sym2.mem_mk_right _ _)⟩
      · intro p z hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact p.1
        · exact p.2
    simp only [sum_ite_eq, mem_filter, ht, true_and, hit]
    rfl

private lemma sum_fixed (P : Prop) [Decidable P] (f : Fin n → ℝ) :
    (∑ i, if P then f i else 0) = if P then ∑ i, f i else 0 := by
  by_cases h : P <;> simp [h]

public theorem sharp : BKLOT.FracThresholdLE (3/4) := by
  intro ε hε
  refine ⟨0, ?_⟩
  intro W _ _ H _ p m _ h
  obtain ⟨tri,bal,sz,dense⟩ := h
  let e (i : Fin 3) : Fin m ≃ {x // p x = i} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact sz i)).symm
  let u (i : Fin 3) (a : Fin m) : W := e i a
  have label (i a) : p (u i a) = i := (e i a).property
  have inj (i) : Function.Injective (u i) :=
    fun _ _ h => (e i).injective (Subtype.ext h)
  have onto (i) (x) (hx : p x = i) : ∃ a, u i a = x := by
    obtain ⟨a,ha⟩ := (e i).surjective ⟨x,hx⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  let M (i j : Fin 3) (a b : Fin m) := decide (H.Adj (u i a) (u j b))
  have out (i j a) : (∑ b, if M i j a b then 1 else 0 : ℕ) = degTo H p (u i a) j := by
    simpa only [M, decide_eq_true_eq] using row_count H p (u i a) j (u j) (inj j) (label j) (onto j)
  have inc (i j b) : (∑ a, if M i j a b then 1 else 0 : ℕ) = degTo H p (u j b) i := by
    refine Eq.trans ?_ (row_count H p (u j b) i (u i) (inj i) (label i) (onto i))
    exact sum_congr rfl fun a _ => by
      simp only [M, decide_eq_true_eq]
      exact if_congr (Iff.intro (fun h => h.symm) (fun h => h.symm)) rfl rfl
  have eqd (i a) : degTo H p (u i a) (i+1) = degTo H p (u i a) (i-1) := by
    simpa only [label] using bal (u i a)
  have low (i j : Fin 3) (hij : j ≠ i) (a) : 3*m ≤ 4 * ∑ b, (if M i j a b then 1 else 0 : ℕ) := by
    rw [out]
    have hd := dense (u i a) j (by rwa [label])
    have d : (3/4 + ε) * m ≤ (degTo H p (u i a) j : ℝ) := by
      simpa only [degTo, and_comm] using hd
    have h' : 3 * (m : ℝ) ≤ 4 * (degTo H p (u i a) j : ℝ) := by
      nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) m)]
    exact_mod_cast h'
  obtain ⟨w,pos,zero,ab,bc,ca⟩ := FractionalTripartite.fractional_decomposition m
    (M 0 1) (M 1 2) (M 2 0)
    (fun a => by rw [out,inc]; exact eqd 0 a)
    (fun b => by rw [out,inc]; exact eqd 1 b)
    (fun c => by rw [out,inc]; exact eqd 2 c)
    (low 0 1 (by decide)) (low 1 2 (by decide)) (low 2 0 (by decide))
  apply spread H (u 0) (u 1) (u 2) w pos
  · intro a b c hw
    have ok : (M 0 1 a b && M 1 2 b c && M 2 0 c a) = true := by
      by_contra h
      exact hw (zero a b c (by simp [h]))
    simp only [M, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨ok.1.1, ok.2.symm, ok.1.2⟩
  have same (i) (a b : Fin m) : u i a = u i b ↔ a = b := (inj i).eq_iff
  have diff (i j : Fin 3) (h : i ≠ j) (a b : Fin m) : u i a ≠ u j b := by
    intro eq
    exact h (by simpa only [label] using congrArg p eq)
  have ma (x a b c : Fin m) : u 0 x ∈ ({u 0 a, u 1 b, u 2 c} : Finset W) ↔ x = a := by
    simp [same, diff 0 1 (by decide), diff 0 2 (by decide)]
  have mb (x a b c : Fin m) : u 1 x ∈ ({u 0 a, u 1 b, u 2 c} : Finset W) ↔ x = b := by
    simp [same, diff 1 0 (by decide), diff 1 2 (by decide)]
  have mc (x a b c : Fin m) : u 2 x ∈ ({u 0 a, u 1 b, u 2 c} : Finset W) ↔ x = c := by
    simp [same, diff 2 0 (by decide), diff 2 1 (by decide)]
  intro x y hxy
  have neq := tri x y hxy
  obtain ⟨i,hi⟩ := show ∃ i, p x = i from ⟨_,rfl⟩
  obtain ⟨j,hj⟩ := show ∃ j, p y = j from ⟨_,rfl⟩
  obtain ⟨a,rfl⟩ := onto i x hi
  obtain ⟨b,rfl⟩ := onto j y hj
  rw [label,label] at neq
  fin_cases i <;> fin_cases j <;> first | exact (neq rfl).elim | skip
  all_goals
    simp only [Fin.zero_eta, Fin.reduceFinMk, ma, mb, mc, ite_and, sum_fixed,
      sum_ite_eq, mem_univ, ite_true]
  · exact (ab a b).trans (ite_eq_left (decide_eq_true hxy))
  · exact (ca b a).trans (ite_eq_left (decide_eq_true hxy.symm))
  · exact (ab b a).trans (ite_eq_left (decide_eq_true hxy.symm))
  · exact (bc a b).trans (ite_eq_left (decide_eq_true hxy))
  · exact (ca a b).trans (ite_eq_left (decide_eq_true hxy))
  · exact (bc b a).trans (ite_eq_left (decide_eq_true hxy.symm))

end Daykin
