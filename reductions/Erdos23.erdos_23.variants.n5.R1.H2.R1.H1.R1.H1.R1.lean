import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R1_H1_R1

/-!
# Structural Reduction of the Remaining Degree-12-Bounded 25-Vertex Core

Reduces `OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R1_H1_R1.H1` by establishing unconditional
structural invariants for any maximal triangle-free counterexample `G` on `Fin 25` with
`93 ≤ |E(G)| ≤ 123`, `Δ(G) ≤ 12`, and `∀ S, 25 < mono(S)`, and partitioning into three
disjoint maximum-degree regimes (`8 ≤ Δ(G) ≤ 12`):

1. **Andrásfai–Erdős–Sós minimum degree bound** (`∃ v, G.degree v ≤ 10`): since `11 > (2/5) * 25`,
   `SimpleGraph.colorable_of_cliqueFree_lt_minDegree` yields a 2-coloring when `δ(G) ≥ 11`.
2. **Global maximum degree lower bound** (`∃ v, 8 ≤ G.degree v`): since `2 * 93 = 186 > 25 * 7`.
3. **Mantel independence number bound** (`α(G) ≤ 14`), sharpened to **`α(G) ≤ 13`** in `H1`
   (`Δ(G) ≤ 10`) via the double-counting identity `|E| + 26 ≤ (25 - |I|) * Δ`.
4. **Neighborhood-cut degree-sum obstruction** (`∀ v, (∑ i ∈ N(v), d(i)) + 26 ≤ |E(G)|`).
5. **Exact core edge window for degree-12 vertices** (`H3`): for every `v` with `d(v) = 12`,
   its 12-vertex induced core `H = G[(insert v N(v))ᶜ]` satisfies `26 ≤ |E(H)| ≤ 36`
   (lower bound from `mono(N(v)) ≥ 26`, upper bound from Mantel's theorem on 12 vertices).

The three disjoint regimes are:
- `H1`: `Δ(G) ≤ 10` (with `8 ≤ Δ(G) ≤ 10`, sharpened `α(G) ≤ 13`, `93 ≤ |E| ≤ 123`).
- `H2`: `Δ(G) = 11` (`∃ v, d(v) = 11`, `∃ w, d(w) ≤ 10`, `α(G) ≤ 14`, `93 ≤ |E| ≤ 123`).
- `H3`: `Δ(G) = 12` (`∃ v, d(v) = 12`, `∃ w, d(w) ≤ 10`, `α(G) ≤ 14`, core `26 ≤ |E(H)| ≤ 36`).
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R1_H1_R1_H1_R1

open Finset SimpleGraph
open scoped Classical BigOperators

private lemma degree_sum_eq (G : SimpleGraph (Fin 25)) (i : Fin 25) :
    (∑ j : Fin 25, if G.Adj i j then (1 : ℕ) else 0) = G.degree i := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]

private lemma total_adj_sum (G : SimpleGraph (Fin 25)) :
    (∑ i : Fin 25, ∑ j : Fin 25, if G.Adj i j then (1 : ℕ) else 0) = 2 * G.edgeFinset.card := by
  simp_rw [degree_sum_eq]
  exact G.sum_degrees_eq_twice_card_edges

private lemma twice_mono_filter_eq (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (S : Finset (Fin 25)) :
    2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card =
      ∑ i : Fin 25, ∑ j : Fin 25, if G.Adj i j ∧ (i ∈ S ↔ j ∈ S) then (1 : ℕ) else 0 := by
  let K : SimpleGraph (Fin 25) :=
    { Adj := fun i j => G.Adj i j ∧ (i ∈ S ↔ j ∈ S)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  have hedge_eq : K.edgeFinset =
      G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeFinset, mem_filter, mem_edgeSet, K, Sym2.mem_iff]
      constructor
      · intro ⟨hab, hiff⟩
        refine ⟨hab, ?_⟩
        intro x hx y hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact Iff.rfl
        · exact hiff
        · exact hiff.symm
        · exact Iff.rfl
      · intro ⟨hab, hall⟩
        exact ⟨hab, hall a (Or.inl rfl) b (Or.inr rfl)⟩
  have hdeg : ∀ i : Fin 25,
      K.degree i = ∑ j : Fin 25, if G.Adj i j ∧ (i ∈ S ↔ j ∈ S) then (1 : ℕ) else 0 := by
    intro i
    rw [← K.card_neighborFinset_eq_degree, K.neighborFinset_eq_filter, card_filter]
  rw [← hedge_eq, ← K.sum_degrees_eq_twice_card_edges]
  exact sum_congr rfl fun i _ => hdeg i

private lemma mono_of_indep (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (I : Finset (Fin 25)) (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ I ↔ y ∈ I))).card +
      (∑ i ∈ I, G.degree i) = G.edgeFinset.card := by
  have h2 := twice_mono_filter_eq G I
  have pt (i j : Fin 25) :
      (if G.Adj i j ∧ (i ∈ I ↔ j ∈ I) then (1 : ℕ) else 0) +
        (if G.Adj i j ∧ i ∈ I then (1 : ℕ) else 0) +
        (if G.Adj i j ∧ j ∈ I then (1 : ℕ) else 0) =
      if G.Adj i j then (1 : ℕ) else 0 := by
    by_cases hij : G.Adj i j <;> by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
      simp [hij, hi, hj]
    exact (hind i hi j hj hij).elim
  have htot := sum_congr (s₁ := (univ : Finset (Fin 25))) rfl
    (fun i _ => sum_congr (s₁ := (univ : Finset (Fin 25))) rfl (fun j _ => pt i j))
  simp only [sum_add_distrib] at htot
  have htot' : (∑ i : Fin 25, ∑ j : Fin 25, if G.Adj i j then (1 : ℕ) else 0) =
      2 * G.edgeFinset.card := by
    convert total_adj_sum G
  have h1 : (∑ i : Fin 25, ∑ j : Fin 25, if G.Adj i j ∧ i ∈ I then (1 : ℕ) else 0) =
      ∑ i ∈ I, G.degree i := by
    trans (∑ i : Fin 25, if i ∈ I then G.degree i else 0)
    · apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ I
      · simp only [hi, and_true, if_true]; convert degree_sum_eq G i
      · simp [hi]
    · simp [sum_ite_mem]
  have h2s : (∑ i : Fin 25, ∑ j : Fin 25, if G.Adj i j ∧ j ∈ I then (1 : ℕ) else 0) =
      ∑ i ∈ I, G.degree i := by
    rw [sum_comm]
    have hswap : (∑ j : Fin 25, ∑ i : Fin 25, if G.Adj i j ∧ j ∈ I then (1 : ℕ) else 0) =
        ∑ j : Fin 25, ∑ i : Fin 25, if G.Adj j i ∧ j ∈ I then (1 : ℕ) else 0 :=
      sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
        by_cases h1 : G.Adj i j
        · by_cases h2 : j ∈ I <;> simp [h1, h1.symm, h2]
        · have h1' : ¬ G.Adj j i := fun h => h1 h.symm
          by_cases h2 : j ∈ I <;> simp [h1, h1', h2]
    rw [hswap]
    exact h1
  rw [h1, h2s, htot', ← h2] at htot
  omega

private lemma mono_of_indep_eq_compl (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (I : Finset (Fin 25)) (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ I ↔ y ∈ I))).card =
      ∑ i ∈ Iᶜ, ∑ j ∈ Iᶜ, if G.Adj i j then (1 : ℕ) else 0 := by
  rw [twice_mono_filter_eq G I]
  have h1 : ∀ i : Fin 25, (∑ j : Fin 25, if G.Adj i j ∧ (i ∈ I ↔ j ∈ I) then (1 : ℕ) else 0) =
      if i ∈ Iᶜ then ∑ j ∈ Iᶜ, if G.Adj i j then (1 : ℕ) else 0 else 0 := by
    intro i
    by_cases hi : i ∈ I
    · have hiC : i ∉ Iᶜ := by simpa using hi
      rw [if_neg hiC]
      apply sum_eq_zero
      intro j _
      rw [if_neg]
      rintro ⟨hij, hiff⟩
      exact hind i hi j (hiff.mp hi) hij
    · have hiC : i ∈ Iᶜ := mem_compl.mpr hi
      rw [if_pos hiC]
      trans (∑ j : Fin 25, if j ∈ Iᶜ then (if G.Adj i j then (1 : ℕ) else 0) else 0)
      · apply sum_congr rfl
        intro j _
        by_cases hj : j ∈ I <;> simp [hi, hj]
      · rw [sum_ite_mem, univ_inter]
  simp_rw [h1]
  rw [sum_ite_mem, univ_inter]

private lemma mantel_vol (G : SimpleGraph (Fin 25)) (tri : G.CliqueFree 3) (S : Finset (Fin 25)) :
    2 * (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then (1 : ℕ) else 0) ≤ S.card ^ 2 := by
  let d : Fin 25 → ℕ := fun x => ∑ j ∈ S, if G.Adj x j then 1 else 0
  let vol : ℕ := ∑ i ∈ S, d i
  have hpair : ∀ i j : Fin 25, G.Adj i j → d i + d j ≤ S.card := by
    intro i j hij
    calc d i + d j
        = ∑ k ∈ S, ((if G.Adj i k then (1 : ℕ) else 0) + (if G.Adj j k then 1 else 0)) := by
          dsimp [d]; rw [← sum_add_distrib]
      _ ≤ ∑ _k ∈ S, (1 : ℕ) := by
          apply sum_le_sum
          intro k _
          by_cases hik : G.Adj i k <;> by_cases hjk : G.Adj j k <;> simp [hik, hjk]
          exact (tri _ (is3Clique_triple_iff.mpr ⟨hij, hik, hjk⟩)).elim
      _ = S.card := by simp
  have hsum_pair :
      (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then d i + d j else 0) ≤ S.card * vol := by
    calc (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then d i + d j else 0)
        ≤ ∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then S.card else 0 :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => by
            by_cases h : G.Adj i j
            · simp [h, hpair i j h]
            · simp [h]
      _ = S.card * vol := by
          simp only [vol, d, mul_sum]
          apply sum_congr rfl; intro i _
          apply sum_congr rfl; intro j _
          by_cases h : G.Adj i j <;> simp [h]
  have hsum_sq :
      (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then d i + d j else 0) = 2 * ∑ i ∈ S, d i ^ 2 := by
    have hsplit : (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then d i + d j else 0) =
        (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then d i else 0) +
        (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then d j else 0) := by
      simp_rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        by_cases h : G.Adj i j <;> simp [h]
    have h1 : (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then d i else 0) = ∑ i ∈ S, d i ^ 2 := by
      apply sum_congr rfl
      intro i _
      trans (d i * ∑ j ∈ S, if G.Adj i j then (1 : ℕ) else 0)
      · rw [mul_sum]
        exact sum_congr rfl fun j _ => by by_cases h : G.Adj i j <;> simp [h]
      · dsimp [d]; rw [pow_two]
    have h2 : (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then d j else 0) = ∑ i ∈ S, d i ^ 2 := by
      rw [sum_comm]
      have hswap : (∑ j ∈ S, ∑ i ∈ S, if G.Adj i j then d j else 0) =
          ∑ j ∈ S, ∑ i ∈ S, if G.Adj j i then d j else 0 :=
        sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [G.adj_comm i j]
      rw [hswap]
      exact h1
    rw [hsplit, h1, h2]
    omega
  have hcs : vol ^ 2 ≤ S.card * ∑ i ∈ S, d i ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ i ∈ S, ∑ j ∈ S, ((d i : ℤ) - (d j : ℤ)) ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have hexp : (∑ i ∈ S, ∑ j ∈ S, ((d i : ℤ) - (d j : ℤ)) ^ 2) =
        2 * (S.card : ℤ) * (∑ i ∈ S, (d i : ℤ) ^ 2) - 2 * (∑ i ∈ S, (d i : ℤ)) ^ 2 := by
      have h1 : ∀ i j : Fin 25, ((d i : ℤ) - (d j : ℤ)) ^ 2 =
          (d i : ℤ) ^ 2 - 2 * ((d i : ℤ) * (d j : ℤ)) + (d j : ℤ) ^ 2 := fun i j => by ring
      simp_rw [h1, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
      ring
    have hvolZ : (∑ i ∈ S, (d i : ℤ)) = (vol : ℤ) := by
      dsimp [vol]; push_cast; rfl
    have hsqZ : (∑ i ∈ S, (d i : ℤ) ^ 2) = ((∑ i ∈ S, d i ^ 2 : ℕ) : ℤ) := by
      push_cast; rfl
    have hleZ : (vol : ℤ) ^ 2 ≤ (S.card : ℤ) * ((∑ i ∈ S, d i ^ 2 : ℕ) : ℤ) := by
      rw [hexp, hvolZ, hsqZ] at hnn
      linarith
    exact_mod_cast hleZ
  have hle : 2 * vol ^ 2 ≤ S.card ^ 2 * vol := by
    have h1 : 2 * ∑ i ∈ S, d i ^ 2 ≤ S.card * vol := hsum_sq ▸ hsum_pair
    calc 2 * vol ^ 2
        ≤ 2 * (S.card * ∑ i ∈ S, d i ^ 2) := Nat.mul_le_mul_left 2 hcs
      _ = S.card * (2 * ∑ i ∈ S, d i ^ 2) := by ring
      _ ≤ S.card * (S.card * vol) := Nat.mul_le_mul_left S.card h1
      _ = S.card ^ 2 * vol := by ring
  change 2 * vol ≤ S.card ^ 2
  by_cases hv : vol = 0
  · rw [hv]; exact Nat.zero_le _
  · have hvpos : 0 < vol := Nat.pos_of_ne_zero hv
    have hmul : (2 * vol) * vol ≤ S.card ^ 2 * vol := by nlinarith
    exact Nat.le_of_mul_le_mul_right hmul hvpos

private lemma exists_deg_le_ten (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3)
    (hnonbip : ∀ S : Finset (Fin 25),
      0 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card) :
    ∃ v : Fin 25, G.degree v ≤ 10 := by
  by_contra hall
  push Not at hall
  have hmin : 10 < G.minDegree := by
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    have := hall v
    omega
  obtain ⟨paint⟩ := colorable_of_cliqueFree_lt_minDegree (G := G) (r := 2) tri
    (by simpa using hmin)
  let S : Finset (Fin 25) := univ.filter (fun x => paint x = 0)
  have hzero : (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro e he hsame
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := (G.mem_edgeFinset).mp he
      have hiff : a ∈ S ↔ b ∈ S := hsame a (by simp) b (by simp)
      have hne : paint a ≠ paint b := paint.valid hab
      have h01 : ∀ x : Fin 25, paint x = 0 ∨ paint x = 1 := fun x => by
        have hlt : (paint x).val < 2 := (paint x).isLt
        by_cases h0 : (paint x).val = 0
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext (by omega))
      simp only [S, mem_filter, mem_univ, true_and] at hiff
      rcases h01 a with ha | ha <;> rcases h01 b with hb | hb
      · exact hne (ha.trans hb.symm)
      · have : paint b = 0 := hiff.mp ha
        exact hne (ha.trans this.symm)
      · have : paint a = 0 := hiff.mpr hb
        exact hne (this.trans hb.symm)
      · exact hne (ha.trans hb.symm)
  have hpos := hnonbip S
  omega

private lemma core_card_eq_mono (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (tri : G.CliqueFree 3) (v : Fin 25) :
    let R := (insert v (G.neighborFinset v))ᶜ
    let H := G.induce (↑R : Set (Fin 25))
    H.edgeFinset.card =
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
        (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))).card := by
  intro R H
  have h2H : 2 * H.edgeFinset.card = ∑ i ∈ R, ∑ j ∈ R, if G.Adj i j then (1 : ℕ) else 0 := by
    rw [← H.sum_degrees_eq_twice_card_edges]
    rw [← sum_coe_sort R (fun i => ∑ j ∈ R, if G.Adj i j then (1 : ℕ) else 0)]
    apply sum_congr rfl
    intro x _
    rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter]
    rw [← sum_coe_sort R (fun j => if G.Adj x.1 j then (1 : ℕ) else 0)]
    apply sum_congr rfl
    intro y _
    by_cases h : G.Adj x.1 y.1 <;> simp [H, h]
  let I := G.neighborFinset v
  have hind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := fun a ha b hb hab =>
    tri _ (is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset v a).mp ha,
      (G.mem_neighborFinset v b).mp hb, hab⟩)
  have h2m := mono_of_indep_eq_compl G I hind
  have hvC : v ∈ Iᶜ := mem_compl.mpr fun h => G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h)
  have hR_eq : R = Iᶜ.erase v := by
    ext x
    simp only [R, I, mem_compl, mem_insert, mem_erase, not_or]
  have hIc_eq : Iᶜ = insert v R := by
    rw [hR_eq, insert_erase hvC]
  have hvR : v ∉ R := by rw [hR_eq]; exact notMem_erase v Iᶜ
  have hsum_eq : (∑ i ∈ Iᶜ, ∑ j ∈ Iᶜ, if G.Adj i j then (1 : ℕ) else 0) =
      ∑ i ∈ R, ∑ j ∈ R, if G.Adj i j then (1 : ℕ) else 0 := by
    rw [hIc_eq, sum_insert hvR, sum_insert hvR, if_neg (G.loopless.irrefl v), zero_add]
    simp_rw [sum_insert hvR]
    have hv1 : (∑ j ∈ R, if G.Adj v j then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun j hj => if_neg fun hvj => by
        rw [hR_eq] at hj
        exact (mem_compl.mp (mem_of_mem_erase hj)) ((G.mem_neighborFinset v j).mpr hvj)
    have hv2 : (∑ i ∈ R, if G.Adj i v then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun i hi => if_neg fun hiv => by
        rw [hR_eq] at hi
        exact (mem_compl.mp (mem_of_mem_erase hi)) ((G.mem_neighborFinset v i).mpr hiv.symm)
    rw [sum_add_distrib, hv1, hv2]
    omega
  have h2m' : 2 * (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))).card =
      ∑ i ∈ R, ∑ j ∈ R, if G.Adj i j then (1 : ℕ) else 0 := by
    rw [← hsum_eq]
    convert h2m
  omega

/-- Low maximum-degree regime (`8 ≤ Δ(G) ≤ 10`), where double-counting sharpens `α(G) ≤ 13`. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 → H = G) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    93 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 123 →
    (∃ v, 8 ≤ G.degree v) → (∀ v, G.degree v ≤ 10) →
    (∀ I : Finset (Fin 25), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 13) →
    (∀ v, (∑ i ∈ G.neighborFinset v, G.degree i) + 26 ≤ G.edgeFinset.card) →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25

/-- Exact maximum-degree-11 regime (`Δ(G) = 11`, `δ(G) ≤ 10`, `α(G) ≤ 14`). -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 → H = G) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    93 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 123 →
    (∃ v, G.degree v ≤ 10) → (∃ v, G.degree v = 11) → (∀ v, G.degree v ≤ 11) →
    (∀ I : Finset (Fin 25), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 14) →
    (∀ v, (∑ i ∈ G.neighborFinset v, G.degree i) + 26 ≤ G.edgeFinset.card) →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25

/-- Exact maximum-degree-12 regime (`Δ(G) = 12`, `δ(G) ≤ 10`, `α(G) ≤ 14`, core `26 ≤ |E(H)| ≤ 36`). -/
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 → H = G) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    93 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 123 →
    (∃ v, G.degree v ≤ 10) → (∃ v, G.degree v = 12) → (∀ v, G.degree v ≤ 12) →
    (∀ I : Finset (Fin 25), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 14) →
    (∀ v, (∑ i ∈ G.neighborFinset v, G.degree i) + 26 ≤ G.edgeFinset.card) →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    (∀ v, G.degree v = 12 →
      let H := G.induce (↑((insert v (G.neighborFinset v))ᶜ) : Set (Fin 25))
      26 ≤ H.edgeFinset.card ∧ H.edgeFinset.card ≤ 36 ∧
      (H.IsBipartite → H.edgeFinset.card < 28 ∨ 65 + H.edgeFinset.card < G.edgeFinset.card)) →
    ∃ S : Finset (Fin 25),
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25

theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 G _ tri maximal common lo hi deg12 neighbor pair core
  by_contra hbad
  push Not at hbad
  have hmin10 : ∃ v : Fin 25, G.degree v ≤ 10 :=
    exists_deg_le_ten G tri fun S => by have := hbad S; omega
  have hge8 : ∃ v : Fin 25, 8 ≤ G.degree v := by
    by_contra hle7
    push Not at hle7
    have hsum : 2 * G.edgeFinset.card ≤ 175 := by
      calc 2 * G.edgeFinset.card = ∑ i : Fin 25, G.degree i := G.sum_degrees_eq_twice_card_edges.symm
        _ ≤ ∑ _i : Fin 25, (7 : ℕ) := sum_le_sum fun i _ => by have := hle7 i; omega
        _ = 175 := by simp
    omega
  have hroot : ∀ v : Fin 25, (∑ i ∈ G.neighborFinset v, G.degree i) + 26 ≤ G.edgeFinset.card := by
    intro v
    have hind : ∀ a ∈ G.neighborFinset v, ∀ b ∈ G.neighborFinset v, ¬ G.Adj a b :=
      fun a ha b hb hab => tri _ (is3Clique_triple_iff.mpr
        ⟨(G.mem_neighborFinset v a).mp ha, (G.mem_neighborFinset v b).mp hb, hab⟩)
    have hm := mono_of_indep G (G.neighborFinset v) hind
    have hn := neighbor v
    omega
  have halph14 : ∀ I : Finset (Fin 25), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 14 := by
    intro I hI
    by_contra hgt
    have hm := mono_of_indep_eq_compl G I hI
    have hman : 2 * (∑ i ∈ Iᶜ, ∑ j ∈ Iᶜ, if G.Adj i j then (1 : ℕ) else 0) ≤ Iᶜ.card ^ 2 := by
      convert mantel_vol G tri Iᶜ
    have hIc : Iᶜ.card ≤ 10 := by rw [card_compl, Fintype.card_fin]; omega
    have hsq : Iᶜ.card ^ 2 ≤ 100 := by nlinarith
    have hc := hbad I
    omega
  by_cases hle10 : ∀ v : Fin 25, G.degree v ≤ 10
  · have halph13 : ∀ I : Finset (Fin 25), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 13 := by
      intro I hI
      have hm := mono_of_indep G I hI
      have hcb := hbad I
      have htot : 2 * G.edgeFinset.card =
          (∑ i ∈ I, G.degree i) + (∑ i ∈ Iᶜ, G.degree i) := by
        rw [← sum_union disjoint_compl_right, union_compl, G.sum_degrees_eq_twice_card_edges]
      have hC : (∑ i ∈ Iᶜ, G.degree i) ≤ 10 * Iᶜ.card := by
        calc (∑ i ∈ Iᶜ, G.degree i)
            ≤ ∑ _i ∈ Iᶜ, (10 : ℕ) := sum_le_sum fun i _ => hle10 i
          _ = 10 * Iᶜ.card := by rw [sum_const, smul_eq_mul]; ring
      have hIc : Iᶜ.card = 25 - I.card := by rw [card_compl, Fintype.card_fin]
      have hI25 : I.card ≤ 25 := by
        calc I.card ≤ (univ : Finset (Fin 25)).card := card_le_univ _
          _ = 25 := Fintype.card_fin 25
      omega
    obtain ⟨S, hS⟩ := h1 G tri maximal common lo hi hge8 hle10 halph13 hroot pair
    exact (not_le_of_gt (hbad S)) hS
  · by_cases hle11 : ∀ v : Fin 25, G.degree v ≤ 11
    · have hex11 : ∃ v : Fin 25, G.degree v = 11 := by
        push Not at hle10
        obtain ⟨v, hv⟩ := hle10
        exact ⟨v, by have := hle11 v; omega⟩
      obtain ⟨S, hS⟩ := h2 G tri maximal common lo hi hmin10 hex11 hle11 halph14 hroot pair
      exact (not_le_of_gt (hbad S)) hS
    · have hex12 : ∃ v : Fin 25, G.degree v = 12 := by
        push Not at hle11
        obtain ⟨v, hv⟩ := hle11
        exact ⟨v, by have := deg12 v; omega⟩
      have hcore' : ∀ v : Fin 25, G.degree v = 12 →
          let H := G.induce (↑((insert v (G.neighborFinset v))ᶜ) : Set (Fin 25))
          26 ≤ H.edgeFinset.card ∧ H.edgeFinset.card ≤ 36 ∧
          (H.IsBipartite → H.edgeFinset.card < 28 ∨ 65 + H.edgeFinset.card < G.edgeFinset.card) := by
        intro v hv
        dsimp only
        have heq := core_card_eq_mono G tri v
        dsimp only at heq
        have hlo26 : 26 ≤ (G.induce (↑((insert v (G.neighborFinset v))ᶜ) : Set (Fin 25))).edgeFinset.card := by
          have := neighbor v
          omega
        have hhi36 : (G.induce (↑((insert v (G.neighborFinset v))ᶜ) : Set (Fin 25))).edgeFinset.card ≤ 36 := by
          let R := (insert v (G.neighborFinset v))ᶜ
          have hman : 2 * (∑ i ∈ R, ∑ j ∈ R, if G.Adj i j then (1 : ℕ) else 0) ≤ R.card ^ 2 := by
            convert mantel_vol G tri R
          have hvN : v ∉ G.neighborFinset v := fun h =>
            G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h)
          have hRcard : R.card = 12 := by
            dsimp [R]
            rw [card_compl, Fintype.card_fin, card_insert_of_notMem hvN,
              G.card_neighborFinset_eq_degree, hv]
          have h2H : 2 * (G.induce (↑R : Set (Fin 25))).edgeFinset.card =
              ∑ i ∈ R, ∑ j ∈ R, if G.Adj i j then (1 : ℕ) else 0 := by
            let H := G.induce (↑R : Set (Fin 25))
            rw [← H.sum_degrees_eq_twice_card_edges]
            rw [← sum_coe_sort R (fun i => ∑ j ∈ R, if G.Adj i j then (1 : ℕ) else 0)]
            apply sum_congr rfl
            intro x _
            rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter]
            rw [← sum_coe_sort R (fun j => if G.Adj x.1 j then (1 : ℕ) else 0)]
            apply sum_congr rfl
            intro y _
            by_cases h : G.Adj x.1 y.1 <;> simp [H, h]
          rw [hRcard, ← h2H] at hman
          dsimp only [R] at hman
          omega
        exact ⟨hlo26, hhi36, core v hv⟩
      obtain ⟨S, hS⟩ := h3 G tri maximal common lo hi hmin10 hex12 deg12 halph14 hroot pair hcore'
      exact (not_le_of_gt (hbad S)) hS

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R1_H1_R1_H1_R1
