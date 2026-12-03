import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R1

/-!
# Structural Reduction of the Order-22 Degree-7..9 Extremal Obstruction

For a maximal triangle-free graph `K` on `Fin 22` with `7 ≤ d(i) ≤ 9`, at most 9 vertices of
degree 7, `84 ≤ |E(K)| ≤ 99`, and every neighborhood cut leaving at least 17 monochromatic
edges, we prove unconditionally (assuming no 2-coloring has `< 17` monochromatic edges):

1. **No two degree-9 vertices are adjacent** (`d(u) + d(v) ≤ 17` for every edge `u ~ v`):
   if `u ~ v` had `d(u) = d(v) = 9`, then `R := (N(u) ∪ N(v))ᶜ` has cardinality 4 and `K[R]` is
   triangle-free (hence bipartite); splitting on `e(R) = 0`, `e(R) = 1`, `e(R) ≥ 2` yields an
   explicit 2-coloring extending `N(u) ↦ true`, `N(v) ↦ false` with at most 16 monochromatic edges.
2. **At most 8 vertices of degree 9** (`|V_9| ≤ 8`), by applying the independent-set cut `S = V_9`.
3. **Tightened edge ceiling** (`|E(K)| ≤ 92`, and `≤ 91` when `δ(K) = 7`), from
   `2 |E(K)| = 176 + |V_9| - |V_7|`.
4. **Independence number bound** (`α(K) ≤ 9`): any 10-element independent set `I` forces
   `18 ≤ |V_9| + |V_7| ≤ 8 + 9 = 17`, contradiction.
5. **Edge-neighborhood cut bound**: for every edge `u ~ v`,
   `e(N(u), N(v)) + 34 ≤ |E(K)|`, via greedy coloring extension on `R = (N(u) ∪ N(v))ᶜ`.
6. **Degree-9 adjacency to degree-7 vertices**: every degree-9 vertex has at least
   `89 - |E(K)|` neighbors of degree 7.

We then split cleanly into:
* `H1`: minimum degree `≥ 8` (`∀ i, 8 ≤ d(i) ≤ 9`, `88 ≤ |E(K)| ≤ 92`, the exact `δ ≥ 4n/11`
  Jin regime on 22 vertices), and
* `H2`: minimum degree `7` (`1 ≤ |V_7| ≤ 9`, `84 ≤ |E(K)| ≤ 91`), carrying all six proved
  structural invariants forward.
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R1_H1_R1

open Finset SimpleGraph
open scoped Classical BigOperators

private lemma degree_sum_eq (K : SimpleGraph (Fin 22)) (i : Fin 22) :
    (∑ j : Fin 22, if K.Adj i j then (1 : ℕ) else 0) = K.degree i := by
  rw [← K.card_neighborFinset_eq_degree, K.neighborFinset_eq_filter, card_filter]

private lemma total_adj_sum (K : SimpleGraph (Fin 22)) :
    (∑ i : Fin 22, ∑ j : Fin 22, if K.Adj i j then (1 : ℕ) else 0) = 2 * K.edgeFinset.card := by
  simp_rw [degree_sum_eq]
  exact K.sum_degrees_eq_twice_card_edges

private lemma mono_of_indep (K : SimpleGraph (Fin 22)) (I : Finset (Fin 22))
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ K.Adj u v) :
    let c : Fin 22 → Bool := fun i => decide (i ∈ I)
    (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
      2 * (∑ i ∈ I, K.degree i) = 2 * K.edgeFinset.card := by
  intro c
  have pt (i j : Fin 22) :
      (if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
        (if K.Adj i j ∧ i ∈ I then (1 : ℕ) else 0) +
        (if K.Adj i j ∧ j ∈ I then (1 : ℕ) else 0) =
      if K.Adj i j then (1 : ℕ) else 0 := by
    by_cases hij : K.Adj i j <;> by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
      simp [c, hij, hi, hj]
    exact (hind i hi j hj hij).elim
  have htot := sum_congr (s₁ := (univ : Finset (Fin 22))) rfl
    (fun i _ => sum_congr (s₁ := (univ : Finset (Fin 22))) rfl (fun j _ => pt i j))
  simp only [sum_add_distrib, total_adj_sum] at htot
  have h1 : (∑ i : Fin 22, ∑ j : Fin 22, if K.Adj i j ∧ i ∈ I then (1 : ℕ) else 0) =
      ∑ i ∈ I, K.degree i := by
    trans (∑ i : Fin 22, if i ∈ I then K.degree i else 0)
    · apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ I
      · simp only [hi, and_true, if_true]; exact degree_sum_eq K i
      · simp [hi]
    · rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  have h2 : (∑ i : Fin 22, ∑ j : Fin 22, if K.Adj i j ∧ j ∈ I then (1 : ℕ) else 0) =
      ∑ i ∈ I, K.degree i := by
    rw [sum_comm]
    have swap : (∑ j : Fin 22, ∑ i : Fin 22, if K.Adj i j ∧ j ∈ I then (1 : ℕ) else 0) =
        ∑ j : Fin 22, ∑ i : Fin 22, if K.Adj j i ∧ j ∈ I then (1 : ℕ) else 0 :=
      sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [K.adj_comm i j]
    rw [swap]
    exact h1
  rw [h1, h2] at htot
  omega

private lemma extend_greedy (K : SimpleGraph (Fin 22)) (W T : Finset (Fin 22))
    (hdis : Disjoint W T) (c0 : Fin 22 → Bool) :
    ∃ c : Fin 22 → Bool, (∀ x ∈ W, c x = c0 x) ∧
      2 * (∑ i ∈ W ∪ T, ∑ j ∈ W ∪ T, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
        (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j then (1 : ℕ) else 0) ≤
      2 * (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) +
        (∑ i ∈ W ∪ T, ∑ j ∈ W ∪ T, if K.Adj i j then (1 : ℕ) else 0) := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨c0, fun _ _ => rfl, by simp⟩
  | @insert w T hw ih =>
    have hdis' : Disjoint W T := hdis.mono_right (subset_insert w T)
    obtain ⟨c, hcW, hbound⟩ := ih hdis'
    let S := W ∪ T
    have hwS : w ∉ S := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact disjoint_left.mp hdis h1 (mem_insert_self w T)
      · exact hw h2
    have hUS : W ∪ insert w T = insert w S := by
      ext x; simp only [S, mem_union, mem_insert]; tauto
    let cnt (b : Bool) : ℕ := ∑ j ∈ S, if K.Adj w j ∧ b = c j then 1 else 0
    have hpart : cnt true + cnt false = ∑ j ∈ S, if K.Adj w j then 1 else 0 := by
      dsimp [cnt]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      cases c j <;> by_cases hadj : K.Adj w j <;> simp [hadj]
    obtain ⟨b, hb⟩ : ∃ b : Bool, 2 * cnt b ≤ ∑ j ∈ S, if K.Adj w j then 1 else 0 := by
      by_cases h : cnt true ≤ cnt false
      · exact ⟨true, by omega⟩
      · exact ⟨false, by omega⟩
    let c' : Fin 22 → Bool := fun x => if x = w then b else c x
    have hc'S : ∀ x ∈ S, c' x = c x := fun x hx => if_neg (fun (e : x = w) => hwS (e ▸ hx))
    have hvol : (∑ i ∈ insert w S, ∑ j ∈ insert w S, if K.Adj i j then (1 : ℕ) else 0) =
        (∑ i ∈ S, ∑ j ∈ S, if K.Adj i j then (1 : ℕ) else 0) +
        2 * (∑ j ∈ S, if K.Adj w j then (1 : ℕ) else 0) := by
      rw [sum_insert hwS]
      simp_rw [sum_insert hwS, K.loopless.irrefl w, if_false, zero_add]
      rw [sum_add_distrib]
      have hsym : (∑ i ∈ S, if K.Adj i w then (1 : ℕ) else 0) =
          ∑ j ∈ S, if K.Adj w j then (1 : ℕ) else 0 :=
        sum_congr rfl fun i _ => by rw [K.adj_comm i w]
      rw [hsym]
      omega
    have hmono : (∑ i ∈ insert w S, ∑ j ∈ insert w S, if K.Adj i j ∧ c' i = c' j then (1 : ℕ) else 0) =
        (∑ i ∈ S, ∑ j ∈ S, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) + 2 * cnt b := by
      rw [sum_insert hwS]
      simp_rw [sum_insert hwS, K.loopless.irrefl w, false_and, if_false, zero_add]
      rw [sum_add_distrib]
      have h1 : (∑ j ∈ S, if K.Adj w j ∧ c' w = c' j then (1 : ℕ) else 0) = cnt b := by
        apply sum_congr rfl
        intro j hj
        simp only [c', if_true, hc'S j hj]
      have h2 : (∑ i ∈ S, if K.Adj i w ∧ c' i = c' w then (1 : ℕ) else 0) = cnt b := by
        apply sum_congr rfl
        intro i hi
        have hcw : c' w = b := if_pos rfl
        simp only [hc'S i hi, hcw, K.adj_comm i w]
        by_cases h1 : K.Adj w i <;> by_cases h2 : b = c i <;> simp [h1, h2, eq_comm]
      have h3 : (∑ i ∈ S, ∑ j ∈ S, if K.Adj i j ∧ c' i = c' j then (1 : ℕ) else 0) =
          ∑ i ∈ S, ∑ j ∈ S, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0 :=
        sum_congr rfl fun i hi => sum_congr rfl fun j hj => by simp only [hc'S i hi, hc'S j hj]
      rw [h1, h2, h3]
      omega
    refine ⟨c', fun x hx => (hc'S x (mem_union_left T hx)).trans (hcW x hx), ?_⟩
    rw [hUS, hmono, hvol]
    dsimp only [S] at *
    omega

private lemma edge_nbhd_cut (K : SimpleGraph (Fin 22)) (tri : K.CliqueFree 3)
    {u v : Fin 22} (uv : K.Adj u v) :
    ∃ c : Fin 22 → Bool,
      (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
        (∑ i ∈ K.neighborFinset u, ∑ j ∈ K.neighborFinset v, if K.Adj i j then (1 : ℕ) else 0) ≤
      K.edgeFinset.card := by
  let Nu := K.neighborFinset u
  let Nv := K.neighborFinset v
  have disj : Disjoint Nu Nv := disjoint_left.mpr fun i hi1 hi2 =>
    tri _ (is3Clique_triple_iff.mpr ⟨uv, (K.mem_neighborFinset u i).mp hi1,
      (K.mem_neighborFinset v i).mp hi2⟩)
  let W := Nu ∪ Nv
  let c0 : Fin 22 → Bool := fun x => decide (x ∈ Nu)
  have hmonoW : (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) = 0 := by
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    rw [if_neg]
    rintro ⟨hij, heq⟩
    rcases mem_union.mp hi with hi1 | hi2 <;> rcases mem_union.mp hj with hj1 | hj2
    · exact tri _ (is3Clique_triple_iff.mpr ⟨(K.mem_neighborFinset u i).mp hi1,
        (K.mem_neighborFinset u j).mp hj1, hij⟩)
    · have hjN : j ∉ Nu := fun h => disjoint_left.mp disj h hj2
      simp [c0, hi1, hjN] at heq
    · have hiN : i ∉ Nu := fun h => disjoint_left.mp disj h hi2
      simp [c0, hj1, hiN] at heq
    · exact tri _ (is3Clique_triple_iff.mpr ⟨(K.mem_neighborFinset v i).mp hi2,
        (K.mem_neighborFinset v j).mp hj2, hij⟩)
  have hvolW : (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j then (1 : ℕ) else 0) =
      2 * (∑ i ∈ Nu, ∑ j ∈ Nv, if K.Adj i j then (1 : ℕ) else 0) := by
    simp only [W, sum_union disj, sum_add_distrib]
    have hNu : (∑ i ∈ Nu, ∑ j ∈ Nu, if K.Adj i j then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun i hi => sum_eq_zero fun j hj => if_neg fun hij =>
        tri _ (is3Clique_triple_iff.mpr ⟨(K.mem_neighborFinset u i).mp hi,
          (K.mem_neighborFinset u j).mp hj, hij⟩)
    have hNv : (∑ i ∈ Nv, ∑ j ∈ Nv, if K.Adj i j then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun i hi => sum_eq_zero fun j hj => if_neg fun hij =>
        tri _ (is3Clique_triple_iff.mpr ⟨(K.mem_neighborFinset v i).mp hi,
          (K.mem_neighborFinset v j).mp hj, hij⟩)
    have hswap : (∑ i ∈ Nv, ∑ j ∈ Nu, if K.Adj i j then (1 : ℕ) else 0) =
        ∑ i ∈ Nu, ∑ j ∈ Nv, if K.Adj i j then (1 : ℕ) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [K.adj_comm j i]
    rw [hNu, hNv, hswap]
    omega
  obtain ⟨c, _, hbound⟩ := extend_greedy K W Wᶜ disjoint_compl_right c0
  have hunion : W ∪ Wᶜ = univ := union_compl W
  rw [hunion, hmonoW, hvolW, total_adj_sum] at hbound
  dsimp only [Nu, Nv] at hbound
  exact ⟨c, by omega⟩

private lemma fin4_bipartite_aux (e01 e02 e03 e12 e13 e23 : Bool) :
    let adj : Fin 4 → Fin 4 → Bool := fun i j =>
      match i.val, j.val with
      | 0, 1 | 1, 0 => e01 | 0, 2 | 2, 0 => e02 | 0, 3 | 3, 0 => e03
      | 1, 2 | 2, 1 => e12 | 1, 3 | 3, 1 => e13 | 2, 3 | 3, 2 => e23
      | _, _ => false
    (∀ i j k : Fin 4, adj i j = true → adj j k = true → adj i k = false) →
    ∃ f : Fin 4 → Bool, ∀ i j : Fin 4, adj i j = true → f i ≠ f j := by
  revert e01 e02 e03 e12 e13 e23
  decide +kernel

private lemma fin4_bipartite (K : SimpleGraph (Fin 22)) (tri : K.CliqueFree 3)
    (R : Finset (Fin 22)) (hR : R.card = 4) :
    ∃ f : Fin 22 → Bool, ∀ i ∈ R, ∀ j ∈ R, K.Adj i j → f i ≠ f j := by
  let e : Fin 4 ≃ R := (Fintype.equivFinOfCardEq (by simpa using hR : Fintype.card R = 4)).symm
  let g (a b : Fin 4) : Bool := decide (K.Adj (e a).1 (e b).1)
  let adj : Fin 4 → Fin 4 → Bool := fun i j =>
    match i.val, j.val with
    | 0, 1 | 1, 0 => g 0 1 | 0, 2 | 2, 0 => g 0 2 | 0, 3 | 3, 0 => g 0 3
    | 1, 2 | 2, 1 => g 1 2 | 1, 3 | 3, 1 => g 1 3 | 2, 3 | 3, 2 => g 2 3
    | _, _ => false
  have hmatch (a b : Fin 4) : adj a b = g a b := by
    fin_cases a <;> fin_cases b <;> dsimp only [adj, g] <;>
      first
      | rfl
      | exact (decide_eq_false (K.loopless.irrefl _)).symm
      | exact decide_eq_decide.mpr (K.adj_comm _ _)
  have htf : ∀ i j k : Fin 4, adj i j = true → adj j k = true → adj i k = false := by
    intro i j k hij hjk
    rw [hmatch] at hij hjk ⊢
    simp only [g, decide_eq_true_eq, decide_eq_false_iff_not] at hij hjk ⊢
    intro hik
    exact tri _ (is3Clique_triple_iff.mpr ⟨hij, hik, hjk⟩)
  obtain ⟨p, hp⟩ := fin4_bipartite_aux (g 0 1) (g 0 2) (g 0 3) (g 1 2) (g 1 3) (g 2 3) htf
  refine ⟨fun x => if hx : x ∈ R then p (e.symm ⟨x, hx⟩) else false, ?_⟩
  intro i hi j hj hij
  simp only [dif_pos hi, dif_pos hj]
  apply hp (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩)
  change adj (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩) = true
  rw [hmatch]
  simp [g, hij]

private lemma mono_from_nbhd_split (K : SimpleGraph (Fin 22)) (tri : K.CliqueFree 3)
    {u v : Fin 22} (uv : K.Adj u v) (col : Fin 22 → Bool)
    (hNu : ∀ x ∈ K.neighborFinset u, col x = true)
    (hNv : ∀ x ∈ K.neighborFinset v, col x = false) :
    let Nu := K.neighborFinset u
    let Nv := K.neighborFinset v
    let R := (Nu ∪ Nv)ᶜ
    let a (x : Fin 22) := (Nu.filter (K.Adj x)).card
    let b (x : Fin 22) := (Nv.filter (K.Adj x)).card
    (∑ i, ∑ j, if K.Adj i j ∧ col i = col j then (1 : ℕ) else 0) =
      (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ col i = col j then (1 : ℕ) else 0) +
      2 * (∑ i ∈ R, if col i = true then a i else b i) := by
  intro Nu Nv R a b
  have disj : Disjoint Nu Nv := disjoint_left.mpr fun i hi1 hi2 =>
    tri _ (is3Clique_triple_iff.mpr ⟨uv, (K.mem_neighborFinset u i).mp hi1,
      (K.mem_neighborFinset v i).mp hi2⟩)
  let W := Nu ∪ Nv
  have hWdis : Disjoint W R := disjoint_compl_right
  have hWun : W ∪ R = univ := union_compl W
  have hzeroW : ∀ i ∈ W, ∀ j ∈ W, ¬ (K.Adj i j ∧ col i = col j) := by
    rintro i hi j hj ⟨hij, heq⟩
    rcases mem_union.mp hi with hi1 | hi2 <;> rcases mem_union.mp hj with hj1 | hj2
    · exact tri _ (is3Clique_triple_iff.mpr ⟨(K.mem_neighborFinset u i).mp hi1,
        (K.mem_neighborFinset u j).mp hj1, hij⟩)
    · rw [hNu i hi1, hNv j hj2] at heq; exact Bool.noConfusion heq
    · rw [hNv i hi2, hNu j hj1] at heq; exact Bool.noConfusion heq
    · exact tri _ (is3Clique_triple_iff.mpr ⟨(K.mem_neighborFinset v i).mp hi2,
        (K.mem_neighborFinset v j).mp hj2, hij⟩)
  have hrow (i : Fin 22) :
      (∑ j ∈ W, if K.Adj i j ∧ col i = col j then (1 : ℕ) else 0) =
      if col i = true then a i else b i := by
    simp only [W, sum_union disj]
    cases hc : col i
    · have h1 : (∑ j ∈ Nu, if K.Adj i j ∧ false = col j then (1 : ℕ) else 0) = 0 :=
        sum_eq_zero fun j hj => by simp [hNu j hj]
      have h2 : (∑ j ∈ Nv, if K.Adj i j ∧ false = col j then (1 : ℕ) else 0) = b i := by
        simp only [b, card_filter]
        exact sum_congr rfl fun j hj => by simp only [hNv j hj, and_true]
      rw [h1, h2]; simp
    · have h1 : (∑ j ∈ Nu, if K.Adj i j ∧ true = col j then (1 : ℕ) else 0) = a i := by
        simp only [a, card_filter]
        exact sum_congr rfl fun j hj => by simp only [hNu j hj, and_true]
      have h2 : (∑ j ∈ Nv, if K.Adj i j ∧ true = col j then (1 : ℕ) else 0) = 0 :=
        sum_eq_zero fun j hj => by simp [hNv j hj]
      rw [h1, h2]; simp
  have hsplit : (∑ i : Fin 22, ∑ j : Fin 22, if K.Adj i j ∧ col i = col j then (1 : ℕ) else 0) =
      (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ col i = col j then (1 : ℕ) else 0) +
      (∑ i ∈ W, ∑ j ∈ R, if K.Adj i j ∧ col i = col j then (1 : ℕ) else 0) +
      (∑ i ∈ R, ∑ j ∈ W, if K.Adj i j ∧ col i = col j then (1 : ℕ) else 0) +
      (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ col i = col j then (1 : ℕ) else 0) := by
    rw [← hWun]
    simp only [sum_union hWdis, sum_add_distrib]
    omega
  have hWW : (∑ i ∈ W, ∑ j ∈ W, if K.Adj i j ∧ col i = col j then (1 : ℕ) else 0) = 0 :=
    sum_eq_zero fun i hi => sum_eq_zero fun j hj => if_neg (hzeroW i hi j hj)
  have hWR : (∑ i ∈ W, ∑ j ∈ R, if K.Adj i j ∧ col i = col j then (1 : ℕ) else 0) =
      ∑ i ∈ R, ∑ j ∈ W, if K.Adj i j ∧ col i = col j then (1 : ℕ) else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      simp only [K.adj_comm j i, eq_comm]
  have hRW : (∑ i ∈ R, ∑ j ∈ W, if K.Adj i j ∧ col i = col j then (1 : ℕ) else 0) =
      ∑ i ∈ R, if col i = true then a i else b i :=
    sum_congr rfl fun i _ => hrow i
  rw [hsplit, hWW, hWR, hRW]
  omega

private lemma deg_split_R (K : SimpleGraph (Fin 22)) (tri : K.CliqueFree 3)
    {u v : Fin 22} (uv : K.Adj u v) (x : Fin 22) :
    let Nu := K.neighborFinset u
    let Nv := K.neighborFinset v
    let R := (Nu ∪ Nv)ᶜ
    (Nu.filter (K.Adj x)).card + (Nv.filter (K.Adj x)).card + (R.filter (K.Adj x)).card =
      K.degree x := by
  intro Nu Nv R
  have disj : Disjoint Nu Nv := disjoint_left.mpr fun i hi1 hi2 =>
    tri _ (is3Clique_triple_iff.mpr ⟨uv, (K.mem_neighborFinset u i).mp hi1,
      (K.mem_neighborFinset v i).mp hi2⟩)
  have h1 : (Nu.filter (K.Adj x)).card + (Nv.filter (K.Adj x)).card =
      ((Nu ∪ Nv).filter (K.Adj x)).card := by
    rw [filter_union, card_union_of_disjoint (disj.mono (filter_subset _ _) (filter_subset _ _))]
  have h2 : ((Nu ∪ Nv).filter (K.Adj x)).card + (R.filter (K.Adj x)).card =
      ((univ : Finset (Fin 22)).filter (K.Adj x)).card := by
    rw [← card_union_of_disjoint (disjoint_compl_right.mono (filter_subset _ _) (filter_subset _ _)),
      ← filter_union, union_compl]
  rw [h1, h2, ← K.neighborFinset_eq_filter, K.card_neighborFinset_eq_degree]

private lemma adj_deg9_cut (K : SimpleGraph (Fin 22)) (tri : K.CliqueFree 3)
    (hdeg9 : ∀ i, K.degree i ≤ 9) {u v : Fin 22} (uv : K.Adj u v)
    (hu : K.degree u = 9) (hv : K.degree v = 9) :
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) < 34 := by
  let Nu := K.neighborFinset u
  let Nv := K.neighborFinset v
  have disj : Disjoint Nu Nv := disjoint_left.mpr fun i hi1 hi2 =>
    tri _ (is3Clique_triple_iff.mpr ⟨uv, (K.mem_neighborFinset u i).mp hi1,
      (K.mem_neighborFinset v i).mp hi2⟩)
  let R := (Nu ∪ Nv)ᶜ
  have hRcard : R.card = 4 := by
    have hW : (Nu ∪ Nv).card = 18 := by
      rw [card_union_of_disjoint disj, K.card_neighborFinset_eq_degree,
        K.card_neighborFinset_eq_degree, hu, hv]
    simp only [R, card_compl, Fintype.card_fin, hW]
  let a (x : Fin 22) := (Nu.filter (K.Adj x)).card
  let b (x : Fin 22) := (Nv.filter (K.Adj x)).card
  let dR (x : Fin 22) := (R.filter (K.Adj x)).card
  have hsplit (x : Fin 22) : a x + b x + dR x = K.degree x := deg_split_R K tri uv x
  let eR : ℕ := ∑ i ∈ R, dR i
  have heR_eq : eR = ∑ i ∈ R, ∑ j ∈ R, if K.Adj i j then (1 : ℕ) else 0 := by
    apply sum_congr rfl
    intro i _
    simp only [dR, card_filter]
  by_cases h0 : eR = 0
  · let c : Fin 22 → Bool := fun x =>
      if x ∈ Nu then true else if x ∈ Nv then false else decide (a x ≤ b x)
    have hNu : ∀ x ∈ Nu, c x = true := fun x hx => by simp [c, hx]
    have hNv : ∀ x ∈ Nv, c x = false := fun x hx => by
      have hx' : x ∉ Nu := fun h => disjoint_left.mp disj h hx
      simp [c, hx, hx']
    have hmono := mono_from_nbhd_split K tri uv c hNu hNv
    dsimp only at hmono
    have hR0 : (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) = 0 := by
      have hle : (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ eR := by
        rw [heR_eq]
        exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
          by_cases h : K.Adj i j <;> by_cases hc : c i = c j <;> simp [h, hc]
      omega
    have hcross : (∑ i ∈ R, if c i = true then a i else b i) ≤ 16 := by
      calc (∑ i ∈ R, if c i = true then a i else b i)
          ≤ ∑ _i ∈ R, (4 : ℕ) := by
            apply sum_le_sum
            intro i hi
            have hiNu : i ∉ Nu := fun h => (mem_compl.mp hi) (mem_union_left Nv h)
            have hiNv : i ∉ Nv := fun h => (mem_compl.mp hi) (mem_union_right Nu h)
            have hci : c i = decide (a i ≤ b i) := by simp [c, hiNu, hiNv]
            have hd := hsplit i
            have hd9 := hdeg9 i
            rw [hci]
            by_cases hab : a i ≤ b i <;> simp [hab] <;> omega
        _ = 16 := by simp [hRcard]
    refine ⟨c, ?_⟩
    rw [hmono]
    dsimp only [Nu, Nv, R, a, b] at hR0 hcross
    omega
  · by_cases h4 : 4 ≤ eR
    · obtain ⟨f, hf⟩ := fin4_bipartite K tri R hRcard
      let c1 : Fin 22 → Bool := fun x =>
        if x ∈ Nu then true else if x ∈ Nv then false else f x
      let c2 : Fin 22 → Bool := fun x =>
        if x ∈ Nu then true else if x ∈ Nv then false else !(f x)
      have hNu1 : ∀ x ∈ Nu, c1 x = true := fun x hx => by simp [c1, hx]
      have hNv1 : ∀ x ∈ Nv, c1 x = false := fun x hx => by
        have hx' : x ∉ Nu := fun h => disjoint_left.mp disj h hx
        simp [c1, hx, hx']
      have hNu2 : ∀ x ∈ Nu, c2 x = true := fun x hx => by simp [c2, hx]
      have hNv2 : ∀ x ∈ Nv, c2 x = false := fun x hx => by
        have hx' : x ∉ Nu := fun h => disjoint_left.mp disj h hx
        simp [c2, hx, hx']
      have hm1 := mono_from_nbhd_split K tri uv c1 hNu1 hNv1
      have hm2 := mono_from_nbhd_split K tri uv c2 hNu2 hNv2
      dsimp only at hm1 hm2
      have hR1 : (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ c1 i = c1 j then (1 : ℕ) else 0) = 0 := by
        apply sum_eq_zero; intro i hi; apply sum_eq_zero; intro j hj; rw [if_neg]
        rintro ⟨hij, heq⟩
        have hi1 : i ∉ Nu := fun h => (mem_compl.mp hi) (mem_union_left Nv h)
        have hi2 : i ∉ Nv := fun h => (mem_compl.mp hi) (mem_union_right Nu h)
        have hj1 : j ∉ Nu := fun h => (mem_compl.mp hj) (mem_union_left Nv h)
        have hj2 : j ∉ Nv := fun h => (mem_compl.mp hj) (mem_union_right Nu h)
        simp only [c1, if_neg hi1, if_neg hi2, if_neg hj1, if_neg hj2] at heq
        exact hf i hi j hj hij heq
      have hR2 : (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ c2 i = c2 j then (1 : ℕ) else 0) = 0 := by
        apply sum_eq_zero; intro i hi; apply sum_eq_zero; intro j hj; rw [if_neg]
        rintro ⟨hij, heq⟩
        have hi1 : i ∉ Nu := fun h => (mem_compl.mp hi) (mem_union_left Nv h)
        have hi2 : i ∉ Nv := fun h => (mem_compl.mp hi) (mem_union_right Nu h)
        have hj1 : j ∉ Nu := fun h => (mem_compl.mp hj) (mem_union_left Nv h)
        have hj2 : j ∉ Nv := fun h => (mem_compl.mp hj) (mem_union_right Nu h)
        simp only [c2, if_neg hi1, if_neg hi2, if_neg hj1, if_neg hj2] at heq
        exact hf i hi j hj hij (by cases hfi : f i <;> cases hfj : f j <;> simp [hfi, hfj] at heq ⊢)
      have hsum : (∑ i ∈ R, if c1 i = true then a i else b i) +
          (∑ i ∈ R, if c2 i = true then a i else b i) = ∑ i ∈ R, (a i + b i) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        have hi1 : i ∉ Nu := fun h => (mem_compl.mp hi) (mem_union_left Nv h)
        have hi2 : i ∉ Nv := fun h => (mem_compl.mp hi) (mem_union_right Nu h)
        simp only [c1, c2, if_neg hi1, if_neg hi2]
        cases f i <;> simp [Nat.add_comm]
      have hab_le : (∑ i ∈ R, (a i + b i)) + eR ≤ 36 := by
        calc (∑ i ∈ R, (a i + b i)) + eR
            = ∑ i ∈ R, (a i + b i + dR i) := by dsimp [eR]; rw [← sum_add_distrib]
          _ = ∑ i ∈ R, K.degree i := sum_congr rfl fun i _ => hsplit i
          _ ≤ ∑ _i ∈ R, (9 : ℕ) := sum_le_sum fun i _ => hdeg9 i
          _ = 36 := by simp [hRcard]
      dsimp only [Nu, Nv, R, a, b] at hR1 hR2 hsum hab_le
      by_cases hcmp : (∑ i ∈ (K.neighborFinset u ∪ K.neighborFinset v)ᶜ,
            if c1 i = true then (K.neighborFinset u |>.filter (K.Adj i)).card
            else (K.neighborFinset v |>.filter (K.Adj i)).card) ≤
          (∑ i ∈ (K.neighborFinset u ∪ K.neighborFinset v)ᶜ,
            if c2 i = true then (K.neighborFinset u |>.filter (K.Adj i)).card
            else (K.neighborFinset v |>.filter (K.Adj i)).card)
      · exact ⟨c1, by rw [hm1, hR1]; omega⟩
      · exact ⟨c2, by rw [hm2, hR2]; omega⟩
    · -- 1 <= eR <= 3; in fact eR = 2 (exactly one undirected edge {x, y} in R)
      have hex : ∃ x ∈ R, ∃ y ∈ R, K.Adj x y := by
        by_contra hnone
        push Not at hnone
        have : eR = 0 := by
          rw [heR_eq]
          exact sum_eq_zero fun i hi => sum_eq_zero fun j hj => if_neg (hnone i hi j hj)
        exact h0 this
      obtain ⟨x, hxR, y, hyR, hxy⟩ := hex
      have hne : x ≠ y := K.ne_of_adj hxy
      have huniq : ∀ i ∈ R, ∀ j ∈ R, K.Adj i j → (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
        intro i hi j hj hij
        by_contra hother
        push Not at hother
        have hpairs : ({(x, y), (y, x), (i, j), (j, i)} : Finset (Fin 22 × Fin 22)).card = 4 := by
          have h1 : (x, y) ≠ (y, x) := fun e => hne (Prod.mk.inj e).1
          have h2 : (x, y) ≠ (i, j) := fun e => hother.1 (Prod.mk.inj e).1.symm (Prod.mk.inj e).2.symm
          have h3 : (x, y) ≠ (j, i) := fun e => hother.2 (Prod.mk.inj e).2.symm (Prod.mk.inj e).1.symm
          have h4 : (y, x) ≠ (i, j) := fun e => hother.2 (Prod.mk.inj e).1.symm (Prod.mk.inj e).2.symm
          have h5 : (y, x) ≠ (j, i) := fun e => hother.1 (Prod.mk.inj e).2.symm (Prod.mk.inj e).1.symm
          have h6 : (i, j) ≠ (j, i) := fun e => K.ne_of_adj hij (Prod.mk.inj e).1
          simp [h1, h2, h3, h4, h5, h6]
        have hsub : ({(x, y), (y, x), (i, j), (j, i)} : Finset (Fin 22 × Fin 22)) ⊆
            (R ×ˢ R).filter (fun p => K.Adj p.1 p.2) := by
          intro p hp
          simp only [mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact mem_filter.mpr ⟨mem_product.mpr ⟨hxR, hyR⟩, hxy⟩
          · exact mem_filter.mpr ⟨mem_product.mpr ⟨hyR, hxR⟩, hxy.symm⟩
          · exact mem_filter.mpr ⟨mem_product.mpr ⟨hi, hj⟩, hij⟩
          · exact mem_filter.mpr ⟨mem_product.mpr ⟨hj, hi⟩, hij.symm⟩
        have hge4 : 4 ≤ ((R ×ˢ R).filter (fun p => K.Adj p.1 p.2)).card := by
          rw [← hpairs]; exact card_le_card hsub
        have hcard_eR : ((R ×ˢ R).filter (fun p => K.Adj p.1 p.2)).card = eR := by
          rw [card_filter, sum_product, heR_eq]
        omega
      have hdx : 1 ≤ dR x := by
        dsimp [dR]
        exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hyR, hxy⟩⟩
      have hdy : 1 ≤ dR y := by
        dsimp [dR]
        exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hxR, hxy.symm⟩⟩
      let bx : Bool := decide (a x + b y ≤ b x + a y)
      let c : Fin 22 → Bool := fun z =>
        if z ∈ Nu then true
        else if z ∈ Nv then false
        else if z = x then bx
        else if z = y then !bx
        else decide (a z ≤ b z)
      have hNu : ∀ z ∈ Nu, c z = true := fun z hz => by simp [c, hz]
      have hNv : ∀ z ∈ Nv, c z = false := fun z hz => by
        have hz' : z ∉ Nu := fun h => disjoint_left.mp disj h hz
        simp [c, hz, hz']
      have hm := mono_from_nbhd_split K tri uv c hNu hNv
      dsimp only at hm
      have hx1 : x ∉ Nu := fun h => (mem_compl.mp hxR) (mem_union_left Nv h)
      have hx2 : x ∉ Nv := fun h => (mem_compl.mp hxR) (mem_union_right Nu h)
      have hy1 : y ∉ Nu := fun h => (mem_compl.mp hyR) (mem_union_left Nv h)
      have hy2 : y ∉ Nv := fun h => (mem_compl.mp hyR) (mem_union_right Nu h)
      have hcx : c x = bx := by simp [c, hx1, hx2]
      have hcy : c y = !bx := by simp [c, hy1, hy2, hne.symm]
      have hR0 : (∑ i ∈ R, ∑ j ∈ R, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) = 0 := by
        apply sum_eq_zero; intro i hi; apply sum_eq_zero; intro j hj; rw [if_neg]
        rintro ⟨hij, heq⟩
        rcases huniq i hi j hj hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hcx, hcy] at heq; cases bx <;> simp at heq
        · rw [hcy, hcx] at heq; cases bx <;> simp at heq
      let R' := (R.erase x).erase y
      have hyRx : y ∈ R.erase x := mem_erase.mpr ⟨hne.symm, hyR⟩
      have hR'card : R'.card = 2 := by
        dsimp [R']
        rw [card_erase_of_mem hyRx, card_erase_of_mem hxR, hRcard]
      have hxy_cost : (if c x = true then a x else b x) + (if c y = true then a y else b y) ≤ 8 := by
        rw [hcx, hcy]
        have hx9 := hdeg9 x
        have hy9 := hdeg9 y
        have hsx := hsplit x
        have hsy := hsplit y
        dsimp [bx]
        by_cases hcmp : a x + b y ≤ b x + a y <;> simp [hcmp] <;> omega
      have hR'_cost : (∑ i ∈ R', if c i = true then a i else b i) ≤ 8 := by
        calc (∑ i ∈ R', if c i = true then a i else b i)
            ≤ ∑ _i ∈ R', (4 : ℕ) := by
              apply sum_le_sum
              intro i hi
              have hiy : i ≠ y := (mem_erase.mp hi).1
              have hiRx := mem_of_mem_erase hi
              have hix : i ≠ x := (mem_erase.mp hiRx).1
              have hiR := mem_of_mem_erase hiRx
              have hi1 : i ∉ Nu := fun h => (mem_compl.mp hiR) (mem_union_left Nv h)
              have hi2 : i ∉ Nv := fun h => (mem_compl.mp hiR) (mem_union_right Nu h)
              have hci : c i = decide (a i ≤ b i) := by simp [c, hi1, hi2, hix, hiy]
              have hs := hsplit i
              have hd9 := hdeg9 i
              rw [hci]
              by_cases hab : a i ≤ b i <;> simp [hab] <;> omega
          _ = 8 := by simp [hR'card]
      have htot_cross : (∑ i ∈ R, if c i = true then a i else b i) =
          (if c x = true then a x else b x) + (if c y = true then a y else b y) +
          (∑ i ∈ R', if c i = true then a i else b i) := by
        have h1 := add_sum_erase R (fun i => if c i = true then a i else b i) hxR
        have h2 := add_sum_erase (R.erase x) (fun i => if c i = true then a i else b i) hyRx
        dsimp [R']
        omega
      refine ⟨c, ?_⟩
      rw [hm, hR0, htot_cross]
      omega

private lemma degree_balance (K : SimpleGraph (Fin 22))
    (hdeg : ∀ i, 7 ≤ K.degree i ∧ K.degree i ≤ 9) :
    let n7 := (univ.filter (fun i => K.degree i ≤ 7)).card
    let n9 := (univ.filter (fun i => K.degree i = 9)).card
    2 * K.edgeFinset.card + n7 = 176 + n9 := by
  intro n7 n9
  have hpt (i : Fin 22) :
      K.degree i + (if K.degree i ≤ 7 then (1 : ℕ) else 0) =
      8 + (if K.degree i = 9 then (1 : ℕ) else 0) := by
    have := hdeg i
    split_ifs <;> omega
  have hsum := sum_congr (s₁ := (univ : Finset (Fin 22))) rfl (fun i _ => hpt i)
  simp only [sum_add_distrib, K.sum_degrees_eq_twice_card_edges, sum_const, card_univ,
    Fintype.card_fin, Nat.nsmul_eq_mul, ← card_filter] at hsum
  dsimp [n7, n9]
  omega

/-- Minimum degree at least 8 (`8 ≤ d(i) ≤ 9`), with `V_9` independent, `|V_9| ≤ 8`,
`88 ≤ |E(K)| ≤ 92`, `α(K) ≤ 9`, and the edge-neighborhood cut bound. -/
def H1 : Prop :=
  ∀ K : SimpleGraph (Fin 22), Maximal (fun T : SimpleGraph (Fin 22) => T.CliqueFree 3) K →
    (∀ i, 8 ≤ K.degree i ∧ K.degree i ≤ 9) →
    (∀ u v, K.Adj u v → K.degree u + K.degree v ≤ 17) →
    (univ.filter (fun i => K.degree i = 9)).card ≤ 8 →
    88 ≤ K.edgeFinset.card → K.edgeFinset.card ≤ 92 →
    (∀ I : Finset (Fin 22), (∀ u ∈ I, ∀ v ∈ I, ¬ K.Adj u v) → I.card ≤ 9) →
    (∀ v, (∑ i ∈ K.neighborFinset v, K.degree i) + 17 ≤ K.edgeFinset.card) →
    (∀ u v, K.Adj u v →
      (∑ i ∈ K.neighborFinset u, ∑ j ∈ K.neighborFinset v, if K.Adj i j then (1 : ℕ) else 0) + 34 ≤
        K.edgeFinset.card) →
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) < 34

/-- Minimum degree 7 (`1 ≤ |V_7| ≤ 9`), with `V_9` independent, `|V_9| ≤ 8`,
`84 ≤ |E(K)| ≤ 91`, `α(K) ≤ 9`, degree-9 adjacency to `V_7`, and the edge-neighborhood cut bound. -/
def H2 : Prop :=
  ∀ K : SimpleGraph (Fin 22), Maximal (fun T : SimpleGraph (Fin 22) => T.CliqueFree 3) K →
    (∀ i, 7 ≤ K.degree i ∧ K.degree i ≤ 9) →
    (∃ i, K.degree i = 7) →
    (univ.filter (fun i => K.degree i ≤ 7)).card ≤ 9 →
    (∀ u v, K.Adj u v → K.degree u + K.degree v ≤ 17) →
    (univ.filter (fun i => K.degree i = 9)).card ≤ 8 →
    84 ≤ K.edgeFinset.card → K.edgeFinset.card ≤ 91 →
    (∀ I : Finset (Fin 22), (∀ u ∈ I, ∀ v ∈ I, ¬ K.Adj u v) → I.card ≤ 9) →
    (∀ v, (∑ i ∈ K.neighborFinset v, K.degree i) + 17 ≤ K.edgeFinset.card) →
    (∀ v, K.degree v = 9 →
      89 ≤ K.edgeFinset.card + ((K.neighborFinset v).filter (fun i => K.degree i = 7)).card) →
    (∀ u v, K.Adj u v →
      (∑ i ∈ K.neighborFinset u, ∑ j ∈ K.neighborFinset v, if K.Adj i j then (1 : ℕ) else 0) + 34 ≤
        K.edgeFinset.card) →
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if K.Adj i j ∧ c i = c j then (1 : ℕ) else 0) < 34

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 K hmax hdeg hn7 hlo hhi hroot
  by_contra hbad
  push Not at hbad
  have hadj17 : ∀ u v, K.Adj u v → K.degree u + K.degree v ≤ 17 := by
    intro u v huv
    by_contra hgt
    have hu : K.degree u = 9 := by have := (hdeg u).2; have := (hdeg v).2; omega
    have hv : K.degree v = 9 := by have := (hdeg u).2; have := (hdeg v).2; omega
    obtain ⟨c, hc⟩ := adj_deg9_cut K hmax.1 (fun i => (hdeg i).2) huv hu hv
    exact (not_lt_of_ge (hbad c)) hc
  have hind9 : ∀ u ∈ univ.filter (fun i => K.degree i = 9),
      ∀ v ∈ univ.filter (fun i => K.degree i = 9), ¬ K.Adj u v := by
    intro u hu v hv huv
    have h1 := (mem_filter.mp hu).2
    have h2 := (mem_filter.mp hv).2
    have := hadj17 u v huv
    omega
  have hV9_cut : 9 * (univ.filter (fun i => K.degree i = 9)).card + 17 ≤ K.edgeFinset.card := by
    have hm := mono_of_indep K (univ.filter (fun i => K.degree i = 9)) hind9
    dsimp only at hm
    have hc := hbad (fun i => decide (i ∈ univ.filter (fun i => K.degree i = 9)))
    have hsum9 : (∑ i ∈ univ.filter (fun i => K.degree i = 9), K.degree i) =
        9 * (univ.filter (fun i => K.degree i = 9)).card := by
      calc (∑ i ∈ univ.filter (fun i => K.degree i = 9), K.degree i)
          = ∑ _i ∈ univ.filter (fun i => K.degree i = 9), 9 :=
            sum_congr rfl fun i hi => (mem_filter.mp hi).2
        _ = 9 * (univ.filter (fun i => K.degree i = 9)).card := by
            simp [Nat.mul_comm]
    rw [hsum9] at hm
    omega
  have hbal := degree_balance K hdeg
  dsimp only at hbal
  have hn9 : (univ.filter (fun i => K.degree i = 9)).card ≤ 8 := by omega
  have he92 : K.edgeFinset.card ≤ 92 := by omega
  have halph : ∀ I : Finset (Fin 22), (∀ u ∈ I, ∀ v ∈ I, ¬ K.Adj u v) → I.card ≤ 9 := by
    intro I hI
    by_contra hbig
    have hm := mono_of_indep K I hI
    dsimp only at hm
    have hc := hbad (fun i => decide (i ∈ I))
    have hIdeg : 8 * I.card ≤ (∑ i ∈ I, K.degree i) + (I.filter (fun i => K.degree i ≤ 7)).card := by
      have hpt (i : Fin 22) : 8 ≤ K.degree i + if K.degree i ≤ 7 then (1 : ℕ) else 0 := by
        have := (hdeg i).1; split_ifs <;> omega
      have h := sum_le_sum (s := I) (fun i _ => hpt i)
      simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_comm I.card, ← card_filter] at h
      exact h
    have hI7 : (I.filter (fun i => K.degree i ≤ 7)).card ≤
        (univ.filter (fun i => K.degree i ≤ 7)).card :=
      card_le_card fun i hi => mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2⟩
    omega
  have hedge_cut : ∀ u v, K.Adj u v →
      (∑ i ∈ K.neighborFinset u, ∑ j ∈ K.neighborFinset v, if K.Adj i j then (1 : ℕ) else 0) + 34 ≤
        K.edgeFinset.card := by
    intro u v huv
    obtain ⟨c, hc⟩ := edge_nbhd_cut K hmax.1 huv
    have hb := hbad c
    omega
  by_cases h7 : ∃ i : Fin 22, K.degree i = 7
  · obtain ⟨i0, hi0⟩ := h7
    have hn7_pos : 1 ≤ (univ.filter (fun i => K.degree i ≤ 7)).card :=
      card_pos.mpr ⟨i0, mem_filter.mpr ⟨mem_univ i0, by omega⟩⟩
    have he91 : K.edgeFinset.card ≤ 91 := by omega
    have hdeg9_7 : ∀ v, K.degree v = 9 →
        89 ≤ K.edgeFinset.card + ((K.neighborFinset v).filter (fun i => K.degree i = 7)).card := by
      intro v hv
      have hpt : ∀ i ∈ K.neighborFinset v,
          K.degree i + (if K.degree i = 7 then (1 : ℕ) else 0) = 8 := by
        intro i hi
        have hadj := (K.mem_neighborFinset v i).mp hi
        have h17 := hadj17 v i hadj
        have hd := hdeg i
        split_ifs <;> omega
      have hsum := sum_congr (s₁ := K.neighborFinset v) rfl hpt
      simp only [sum_add_distrib, sum_const, K.card_neighborFinset_eq_degree, hv,
        Nat.nsmul_eq_mul, ← card_filter] at hsum
      have hr := hroot v
      omega
    obtain ⟨c, hc⟩ := h2 K hmax hdeg ⟨i0, hi0⟩ hn7 hadj17 hn9 hlo he91 halph hroot hdeg9_7 hedge_cut
    exact (not_lt_of_ge (hbad c)) hc
  · have hdeg8 : ∀ i : Fin 22, 8 ≤ K.degree i ∧ K.degree i ≤ 9 := fun i => by
      have := hdeg i
      have hne7 : K.degree i ≠ 7 := fun e => h7 ⟨i, e⟩
      omega
    have hn7_zero : (univ.filter (fun i => K.degree i ≤ 7)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro i _
      have := (hdeg8 i).1
      omega
    have he88 : 88 ≤ K.edgeFinset.card := by omega
    obtain ⟨c, hc⟩ := h1 K hmax hdeg8 hadj17 hn9 he88 he92 halph hroot hedge_cut
    exact (not_lt_of_ge (hbad c)) hc

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H2_R1_H2_R1_H1_R1
