import OMAReductions.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R1

/-!
# Structural Reduction of Maximal Order-22 Extremizers with at Least 13 Neighborhoods

Reduces `OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R1.H3` by proving unconditional
structural theorems for every maximal triangle-free counterexample `G` on `Fin 22` with
`∀ c, 34 < loss G c`, and partitioning into three disjoint maximum-degree regimes:

1. **Diameter at most 2** (`∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z`), hence
   every neighborhood degree sum satisfies `21 ≤ ∑_{i ∈ N(v)} d(i)`.
2. **Andrásfai–Erdős–Sós minimum degree ceiling** (`∃ v, G.degree v ≤ 8`), since `9 > (2/5) * 22`
   forces `G` to be bipartite.
3. **Mantel maximum-degree and independence ceilings** (`∀ v, G.degree v ≤ 12`, `α(G) ≤ 13`),
   and minimum degree lower bound `∀ v, 2 ≤ G.degree v`.
4. **Neighborhood-cut and edge-neighborhood-cut obstructions** (`∑_{N(v)} d + 18 ≤ |E|` and
   `e(N(u), N(v)) + 36 ≤ |E|`), yielding the global edge window `45 ≤ |E(G)| ≤ 103`.
5. **Independent degree-9 core when `Δ(G) = 9`** (`H2`): when `∀ v, G.degree v ≤ 9`, any adjacent
   pair of degree-9 vertices has `|(N(u) ∪ N(v))ᶜ| = 4`, whose 4-vertex induced subgraph is
   bipartite and extends to a 2-coloring with at most 32 ordered monochromatic edges (`≤ 34`).
   Hence `V_9` is independent (`d(u) + d(v) ≤ 17`), `|V_9| ≤ 8`, and `|E(G)| ≤ 92`.

The three disjoint regimes are:
- `H1`: `Δ(G) ≤ 8` (forces `45 ≤ |E(G)| ≤ 88`).
- `H2`: `Δ(G) = 9` (forces `V_9` independent, `|V_9| ≤ 8`, `45 ≤ |E(G)| ≤ 92`).
- `H3`: `10 ≤ Δ(G) ≤ 12` (forces `45 ≤ |E(G)| ≤ 103`).
-/

namespace OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R1_H3_R1

open Finset SimpleGraph
open scoped Classical BigOperators

private lemma degree_sum_eq (G : SimpleGraph (Fin 22)) (i : Fin 22) :
    (∑ j : Fin 22, if G.Adj i j then (1 : ℕ) else 0) = G.degree i := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]

private lemma total_adj_sum (G : SimpleGraph (Fin 22)) :
    (∑ i : Fin 22, ∑ j : Fin 22, if G.Adj i j then (1 : ℕ) else 0) = 2 * G.edgeFinset.card := by
  simp_rw [degree_sum_eq]
  exact G.sum_degrees_eq_twice_card_edges

private lemma mono_even (G : SimpleGraph (Fin 22)) (c : Fin 22 → Bool) :
    ∃ m : ℕ, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) = 2 * m := by
  let H : SimpleGraph (Fin 22) :=
    { Adj := fun i j => G.Adj i j ∧ c i = c j
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  refine ⟨H.edgeFinset.card, ?_⟩
  rw [← H.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro i _
  rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter]

private lemma diam_le_two (G : SimpleGraph (Fin 22))
    (hmax : Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G) :
    ∀ x y : Fin 22, x ≠ y → ¬ G.Adj x y → ∃ z : Fin 22, G.Adj x z ∧ G.Adj y z := by
  intro x y hne hna
  by_contra hno
  push Not at hno
  let G' : SimpleGraph (Fin 22) :=
    { Adj := fun a b => G.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)
      symm := ⟨fun _ _ h => by
        rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      loopless := ⟨fun _ h => by
        rcases h with h | ⟨rfl, hxy⟩ | ⟨rfl, hyx⟩
        · exact G.loopless.irrefl _ h
        · exact hne hxy
        · exact hne hyx.symm⟩ }
  have hle : G ≤ G' := fun _ _ h => Or.inl h
  have htri' : G'.CliqueFree 3 := by
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp ht
    have hne_ab : a ≠ b := G'.ne_of_adj hab
    have hne_ac : a ≠ c := G'.ne_of_adj hac
    have hne_bc : b ≠ c := G'.ne_of_adj hbc
    have hxy : ∀ p q r : Fin 22, p ≠ r → q ≠ r → G'.Adj p r → G'.Adj q r →
        ((p = x ∧ q = y) ∨ (p = y ∧ q = x)) → False := by
      rintro p q r hpr hqr hadj1 hadj2 (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · have g1 : G.Adj p r := by rcases hadj1 with h | ⟨_, rfl⟩ | ⟨h, _⟩; exact h; exact (hqr rfl).elim; exact (hne h).elim
        have g2 : G.Adj q r := by rcases hadj2 with h | ⟨h, _⟩ | ⟨_, rfl⟩; exact h; exact (hne h.symm).elim; exact (hpr rfl).elim
        exact hno r g1 g2
      · have g1 : G.Adj p r := by rcases hadj1 with h | ⟨h, _⟩ | ⟨_, rfl⟩; exact h; exact (hne h.symm).elim; exact (hqr rfl).elim
        have g2 : G.Adj q r := by rcases hadj2 with h | ⟨_, rfl⟩ | ⟨h, _⟩; exact h; exact (hpr rfl).elim; exact (hne h).elim
        exact hno r g2 g1
    rcases hab with habG | habNew
    · rcases hac with hacG | hacNew
      · rcases hbc with hbcG | hbcNew
        · exact hmax.prop _ (is3Clique_triple_iff.mpr ⟨habG, hacG, hbcG⟩)
        · exact hxy b c a hne_ab.symm hne_ac.symm (Or.inl habG.symm) (Or.inl hacG.symm) hbcNew
      · exact hxy a c b hne_ab hne_bc.symm (Or.inl habG) hbc.symm hacNew
    · exact hxy a b c hne_ac hne_bc hac hbc habNew
  have hG'le : G' ≤ G := hmax.le_of_ge htri' hle
  exact hna (hG'le (Or.inr (Or.inl ⟨rfl, rfl⟩)))

private lemma nbhd_deg_sum_ge (G : SimpleGraph (Fin 22))
    (hdiam : ∀ x y : Fin 22, x ≠ y → ¬ G.Adj x y → ∃ z : Fin 22, G.Adj x z ∧ G.Adj y z)
    (v : Fin 22) :
    21 ≤ ∑ i ∈ G.neighborFinset v, G.degree i := by
  let Nv := G.neighborFinset v
  let R := (insert v Nv)ᶜ
  have hvNv : v ∉ Nv := fun h => G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h)
  have hRcard : R.card + Nv.card + 1 = 22 := by
    have h1 : (insert v Nv).card = Nv.card + 1 := card_insert_of_notMem hvNv
    have h2 : R.card + (insert v Nv).card = 22 := by
      dsimp [R]
      rw [card_compl, Fintype.card_fin]
      have : (insert v Nv).card ≤ 22 := by
        calc (insert v Nv).card ≤ (univ : Finset (Fin 22)).card := card_le_univ _
          _ = 22 := Fintype.card_fin 22
      omega
    omega
  have hcover : R.card ≤ ∑ i ∈ Nv, ∑ w ∈ R, if G.Adj i w then (1 : ℕ) else 0 := by
    rw [sum_comm]
    calc R.card = ∑ _w ∈ R, (1 : ℕ) := by simp
      _ ≤ ∑ w ∈ R, ∑ i ∈ Nv, if G.Adj i w then (1 : ℕ) else 0 := by
          apply sum_le_sum
          intro w hw
          have hnot : w ∉ insert v Nv := mem_compl.mp hw
          have hne : v ≠ w := fun e => hnot (e ▸ mem_insert_self v Nv)
          have hna : ¬ G.Adj v w := fun h => hnot (mem_insert_of_mem ((G.mem_neighborFinset v w).mpr h))
          obtain ⟨z, hvz, hwz⟩ := hdiam v w hne hna
          have hzNv : z ∈ Nv := (G.mem_neighborFinset v z).mpr hvz
          calc (1 : ℕ) = if G.Adj z w then (1 : ℕ) else 0 := (if_pos hwz.symm).symm
            _ ≤ ∑ i ∈ Nv, if G.Adj i w then (1 : ℕ) else 0 :=
                single_le_sum (f := fun i => if G.Adj i w then (1 : ℕ) else 0)
                  (fun _ _ => Nat.zero_le _) hzNv
  have hrow : ∀ i ∈ Nv, (∑ w ∈ R, if G.Adj i w then (1 : ℕ) else 0) + 1 ≤ G.degree i := by
    intro i hi
    have hvi : G.Adj i v := ((G.mem_neighborFinset v i).mp hi).symm
    have hvR : v ∉ R := fun h => (mem_compl.mp h) (mem_insert_self v Nv)
    rw [← degree_sum_eq]
    have hsub : insert v R ⊆ univ := subset_univ _
    calc (∑ w ∈ R, if G.Adj i w then (1 : ℕ) else 0) + 1
        = (if G.Adj i v then (1 : ℕ) else 0) + ∑ w ∈ R, if G.Adj i w then (1 : ℕ) else 0 := by
          rw [if_pos hvi]; omega
      _ = ∑ w ∈ insert v R, if G.Adj i w then (1 : ℕ) else 0 := by rw [sum_insert hvR]
      _ ≤ ∑ w ∈ univ, if G.Adj i w then (1 : ℕ) else 0 :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  have hsum : (∑ i ∈ Nv, ∑ w ∈ R, if G.Adj i w then (1 : ℕ) else 0) + Nv.card ≤
      ∑ i ∈ Nv, G.degree i := by
    have := sum_le_sum hrow
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at this
    exact this
  dsimp only [Nv] at hRcard hcover hsum
  omega

private lemma mono_of_indep (G : SimpleGraph (Fin 22)) (I : Finset (Fin 22))
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    let c : Fin 22 → Bool := fun i => decide (i ∈ I)
    (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
      2 * (∑ i ∈ I, G.degree i) = 2 * G.edgeFinset.card := by
  intro c
  have pt (i j : Fin 22) :
      (if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
        (if G.Adj i j ∧ i ∈ I then (1 : ℕ) else 0) +
        (if G.Adj i j ∧ j ∈ I then (1 : ℕ) else 0) =
      if G.Adj i j then (1 : ℕ) else 0 := by
    by_cases hij : G.Adj i j <;> by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;>
      simp [c, hij, hi, hj]
    exact (hind i hi j hj hij).elim
  have htot := sum_congr (s₁ := (univ : Finset (Fin 22))) rfl
    (fun i _ => sum_congr (s₁ := (univ : Finset (Fin 22))) rfl (fun j _ => pt i j))
  simp only [sum_add_distrib, total_adj_sum] at htot
  have h1 : (∑ i : Fin 22, ∑ j : Fin 22, if G.Adj i j ∧ i ∈ I then (1 : ℕ) else 0) =
      ∑ i ∈ I, G.degree i := by
    trans (∑ i : Fin 22, if i ∈ I then G.degree i else 0)
    · apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ I
      · simp only [hi, and_true, if_true]; exact degree_sum_eq G i
      · simp [hi]
    · simp [sum_ite_mem]
  have h2 : (∑ i : Fin 22, ∑ j : Fin 22, if G.Adj i j ∧ j ∈ I then (1 : ℕ) else 0) =
      ∑ i ∈ I, G.degree i := by
    rw [sum_comm]
    have hswap : (∑ j : Fin 22, ∑ i : Fin 22, if G.Adj i j ∧ j ∈ I then (1 : ℕ) else 0) =
        ∑ j : Fin 22, ∑ i : Fin 22, if G.Adj j i ∧ j ∈ I then (1 : ℕ) else 0 :=
      sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [G.adj_comm i j]
    rw [hswap]
    exact h1
  rw [h1, h2] at htot
  omega

private lemma mono_of_indep_eq_compl (G : SimpleGraph (Fin 22)) (I : Finset (Fin 22))
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    let c : Fin 22 → Bool := fun i => decide (i ∈ I)
    (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
      ∑ i ∈ Iᶜ, ∑ j ∈ Iᶜ, if G.Adj i j then (1 : ℕ) else 0 := by
  intro c
  have h1 : ∀ i : Fin 22, (∑ j : Fin 22, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
      if i ∈ Iᶜ then ∑ j ∈ Iᶜ, if G.Adj i j then (1 : ℕ) else 0 else 0 := by
    intro i
    by_cases hi : i ∈ I
    · have hiC : i ∉ Iᶜ := by simpa using hi
      rw [if_neg hiC]
      apply sum_eq_zero
      intro j _
      rw [if_neg]
      rintro ⟨hij, heq⟩
      have hj : j ∈ I := by
        by_contra hj
        simp [c, hi, hj] at heq
      exact hind i hi j hj hij
    · have hiC : i ∈ Iᶜ := mem_compl.mpr hi
      rw [if_pos hiC]
      trans (∑ j : Fin 22, if j ∈ Iᶜ then (if G.Adj i j then (1 : ℕ) else 0) else 0)
      · apply sum_congr rfl
        intro j _
        by_cases hj : j ∈ I <;> simp [c, hi, hj]
      · rw [sum_ite_mem, univ_inter]
  simp_rw [h1]
  rw [sum_ite_mem, univ_inter]

private lemma mantel_vol (G : SimpleGraph (Fin 22)) (tri : G.CliqueFree 3) (S : Finset (Fin 22)) :
    2 * (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then (1 : ℕ) else 0) ≤ S.card ^ 2 := by
  let d : Fin 22 → ℕ := fun x => ∑ j ∈ S, if G.Adj x j then 1 else 0
  let vol : ℕ := ∑ i ∈ S, d i
  have hpair : ∀ i j : Fin 22, G.Adj i j → d i + d j ≤ S.card := by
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
      have h1 : ∀ i j : Fin 22, ((d i : ℤ) - (d j : ℤ)) ^ 2 =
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

private lemma nbhd_mantel_cut (G : SimpleGraph (Fin 22)) (tri : G.CliqueFree 3) (v : Fin 22) :
    let c : Fin 22 → Bool := fun i => decide (i ∈ G.neighborFinset v)
    2 * (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ (21 - G.degree v) ^ 2 := by
  intro c
  let I := G.neighborFinset v
  have hind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := fun a ha b hb hab =>
    tri _ (is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset v a).mp ha,
      (G.mem_neighborFinset v b).mp hb, hab⟩)
  have hmc := mono_of_indep_eq_compl G I hind
  dsimp only at hmc
  have hvC : v ∈ Iᶜ := mem_compl.mpr fun h => G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h)
  let S := Iᶜ.erase v
  have hS_eq : (∑ i ∈ Iᶜ, ∑ j ∈ Iᶜ, if G.Adj i j then (1 : ℕ) else 0) =
      ∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then (1 : ℕ) else 0 := by
    have hI_eq : Iᶜ = insert v S := (insert_erase hvC).symm
    have hnot : v ∉ S := notMem_erase v Iᶜ
    rw [hI_eq, sum_insert hnot]
    rw [sum_insert hnot, if_neg (G.loopless.irrefl v), zero_add]
    simp_rw [sum_insert hnot]
    have hv1 : (∑ j ∈ S, if G.Adj v j then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun j hj => if_neg fun hvj =>
        (mem_compl.mp (mem_of_mem_erase hj)) ((G.mem_neighborFinset v j).mpr hvj)
    have hv2 : (∑ i ∈ S, if G.Adj i v then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun i hi => if_neg fun hiv =>
        (mem_compl.mp (mem_of_mem_erase hi)) ((G.mem_neighborFinset v i).mpr hiv.symm)
    rw [sum_add_distrib, hv1, hv2]
    omega
  have hScard : S.card = 21 - G.degree v := by
    have hIc : Iᶜ.card = 22 - G.degree v := by
      rw [card_compl, Fintype.card_fin, G.card_neighborFinset_eq_degree]
    have hdeg_le : G.degree v ≤ 21 := by
      have : I.card < 22 := by
        have hlt : I ⊂ univ := ssubset_univ_iff.mpr fun h => by
          have hvI : v ∈ I := by rw [h]; exact mem_univ v
          exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp hvI)
        simpa using card_lt_card hlt
      rw [G.card_neighborFinset_eq_degree] at this
      omega
    dsimp [S]
    rw [card_erase_of_mem hvC, hIc]
    omega
  rw [hmc, hS_eq, ← hScard]
  exact mantel_vol G tri S

private lemma extend_greedy (G : SimpleGraph (Fin 22)) (W T : Finset (Fin 22))
    (hdis : Disjoint W T) (c0 : Fin 22 → Bool) :
    ∃ c : Fin 22 → Bool, (∀ x ∈ W, c x = c0 x) ∧
      2 * (∑ i ∈ W ∪ T, ∑ j ∈ W ∪ T, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
        (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j then (1 : ℕ) else 0) ≤
      2 * (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) +
        (∑ i ∈ W ∪ T, ∑ j ∈ W ∪ T, if G.Adj i j then (1 : ℕ) else 0) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨c0, fun _ _ => rfl, by simp⟩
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
    let cnt (b : Bool) : ℕ := ∑ j ∈ S, if G.Adj w j ∧ b = c j then 1 else 0
    have hpart : cnt true + cnt false = ∑ j ∈ S, if G.Adj w j then 1 else 0 := by
      dsimp [cnt]
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      cases c j <;> by_cases hadj : G.Adj w j <;> simp [hadj]
    obtain ⟨b, hb⟩ : ∃ b : Bool, 2 * cnt b ≤ ∑ j ∈ S, if G.Adj w j then 1 else 0 := by
      by_cases h : cnt true ≤ cnt false
      · exact ⟨true, by omega⟩
      · exact ⟨false, by omega⟩
    let c' : Fin 22 → Bool := fun x => if x = w then b else c x
    have hc'S : ∀ x ∈ S, c' x = c x := fun x hx => if_neg (fun (e : x = w) => hwS (e ▸ hx))
    have hvol : (∑ i ∈ insert w S, ∑ j ∈ insert w S, if G.Adj i j then (1 : ℕ) else 0) =
        (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j then (1 : ℕ) else 0) +
        2 * (∑ j ∈ S, if G.Adj w j then (1 : ℕ) else 0) := by
      rw [sum_insert hwS]
      simp_rw [sum_insert hwS, G.loopless.irrefl w, if_false, zero_add]
      rw [sum_add_distrib]
      have hsym : (∑ i ∈ S, if G.Adj i w then (1 : ℕ) else 0) =
          ∑ j ∈ S, if G.Adj w j then (1 : ℕ) else 0 :=
        sum_congr rfl fun i _ => by rw [G.adj_comm i w]
      rw [hsym]
      omega
    have hmono : (∑ i ∈ insert w S, ∑ j ∈ insert w S, if G.Adj i j ∧ c' i = c' j then (1 : ℕ) else 0) =
        (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) + 2 * cnt b := by
      rw [sum_insert hwS]
      simp_rw [sum_insert hwS, G.loopless.irrefl w, false_and, if_false, zero_add]
      rw [sum_add_distrib]
      have h1 : (∑ j ∈ S, if G.Adj w j ∧ c' w = c' j then (1 : ℕ) else 0) = cnt b := by
        apply sum_congr rfl
        intro j hj
        simp only [c', if_true, hc'S j hj]
      have h2 : (∑ i ∈ S, if G.Adj i w ∧ c' i = c' w then (1 : ℕ) else 0) = cnt b := by
        apply sum_congr rfl
        intro i hi
        have hcw : c' w = b := if_pos rfl
        simp only [hc'S i hi, hcw, G.adj_comm i w]
        by_cases h1 : G.Adj w i <;> by_cases h2 : b = c i <;> simp [h1, h2, eq_comm]
      have h3 : (∑ i ∈ S, ∑ j ∈ S, if G.Adj i j ∧ c' i = c' j then (1 : ℕ) else 0) =
          ∑ i ∈ S, ∑ j ∈ S, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0 :=
        sum_congr rfl fun i hi => sum_congr rfl fun j hj => by simp only [hc'S i hi, hc'S j hj]
      rw [h1, h2, h3]
      omega
    refine ⟨c', fun x hx => (hc'S x (mem_union_left T hx)).trans (hcW x hx), ?_⟩
    rw [hUS, hmono, hvol]
    dsimp only [S] at *
    omega

private lemma edge_nbhd_cut (G : SimpleGraph (Fin 22)) (tri : G.CliqueFree 3)
    {u v : Fin 22} (uv : G.Adj u v) :
    ∃ c : Fin 22 → Bool,
      (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
        (∑ i ∈ G.neighborFinset u, ∑ j ∈ G.neighborFinset v, if G.Adj i j then (1 : ℕ) else 0) ≤
      G.edgeFinset.card := by
  let Nu := G.neighborFinset u
  let Nv := G.neighborFinset v
  have disj : Disjoint Nu Nv := disjoint_left.mpr fun i hi1 hi2 =>
    tri _ (is3Clique_triple_iff.mpr ⟨uv, (G.mem_neighborFinset u i).mp hi1,
      (G.mem_neighborFinset v i).mp hi2⟩)
  let W := Nu ∪ Nv
  let c0 : Fin 22 → Bool := fun x => decide (x ∈ Nu)
  have hmonoW : (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j ∧ c0 i = c0 j then (1 : ℕ) else 0) = 0 := by
    apply sum_eq_zero; intro i hi; apply sum_eq_zero; intro j hj; rw [if_neg]
    rintro ⟨hij, heq⟩
    rcases mem_union.mp hi with hi1 | hi2 <;> rcases mem_union.mp hj with hj1 | hj2
    · exact tri _ (is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset u i).mp hi1,
        (G.mem_neighborFinset u j).mp hj1, hij⟩)
    · have hjN : j ∉ Nu := fun h => disjoint_left.mp disj h hj2
      simp [c0, hi1, hjN] at heq
    · have hiN : i ∉ Nu := fun h => disjoint_left.mp disj h hi2
      simp [c0, hj1, hiN] at heq
    · exact tri _ (is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset v i).mp hi2,
        (G.mem_neighborFinset v j).mp hj2, hij⟩)
  have hvolW : (∑ i ∈ W, ∑ j ∈ W, if G.Adj i j then (1 : ℕ) else 0) =
      2 * (∑ i ∈ Nu, ∑ j ∈ Nv, if G.Adj i j then (1 : ℕ) else 0) := by
    simp only [W, sum_union disj, sum_add_distrib]
    have hNu : (∑ i ∈ Nu, ∑ j ∈ Nu, if G.Adj i j then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun i hi => sum_eq_zero fun j hj => if_neg fun hij =>
        tri _ (is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset u i).mp hi,
          (G.mem_neighborFinset u j).mp hj, hij⟩)
    have hNv : (∑ i ∈ Nv, ∑ j ∈ Nv, if G.Adj i j then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun i hi => sum_eq_zero fun j hj => if_neg fun hij =>
        tri _ (is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset v i).mp hi,
          (G.mem_neighborFinset v j).mp hj, hij⟩)
    have hswap : (∑ i ∈ Nv, ∑ j ∈ Nu, if G.Adj i j then (1 : ℕ) else 0) =
        ∑ i ∈ Nu, ∑ j ∈ Nv, if G.Adj i j then (1 : ℕ) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [G.adj_comm j i]
    rw [hNu, hNv, hswap]
    omega
  obtain ⟨c, _, hbound⟩ := extend_greedy G W Wᶜ disjoint_compl_right c0
  have hunion : W ∪ Wᶜ = univ := union_compl W
  rw [hunion, hmonoW, hvolW, total_adj_sum] at hbound
  dsimp only [Nu, Nv] at hbound
  exact ⟨c, by omega⟩

private lemma edge_nbhd_ge_deg (G : SimpleGraph (Fin 22)) {u v : Fin 22} (uv : G.Adj u v) :
    G.degree u + G.degree v ≤
      (∑ i ∈ G.neighborFinset u, ∑ j ∈ G.neighborFinset v, if G.Adj i j then (1 : ℕ) else 0) + 1 := by
  let Nu := G.neighborFinset u
  let Nv := G.neighborFinset v
  have hvNu : v ∈ Nu := (G.mem_neighborFinset u v).mpr uv
  have huNv : u ∈ Nv := (G.mem_neighborFinset v u).mpr uv.symm
  have h1 : (∑ i ∈ Nu, ∑ j ∈ Nv, if G.Adj i j then (1 : ℕ) else 0) =
      (∑ j ∈ Nv, if G.Adj v j then (1 : ℕ) else 0) +
      (∑ i ∈ Nu.erase v, ∑ j ∈ Nv, if G.Adj i j then (1 : ℕ) else 0) :=
    (add_sum_erase Nu (fun i => ∑ j ∈ Nv, if G.Adj i j then (1 : ℕ) else 0) hvNu).symm
  have hrow_v : (∑ j ∈ Nv, if G.Adj v j then (1 : ℕ) else 0) = G.degree v := by
    calc (∑ j ∈ Nv, if G.Adj v j then (1 : ℕ) else 0)
        = ∑ _j ∈ Nv, (1 : ℕ) := sum_congr rfl fun j hj => if_pos ((G.mem_neighborFinset v j).mp hj)
      _ = G.degree v := by simp [Nv, G.card_neighborFinset_eq_degree]
  have hcol_u : G.degree u - 1 ≤
      ∑ i ∈ Nu.erase v, ∑ j ∈ Nv, if G.Adj i j then (1 : ℕ) else 0 := by
    calc G.degree u - 1 = (Nu.erase v).card := by
          rw [card_erase_of_mem hvNu, G.card_neighborFinset_eq_degree]
      _ = ∑ _i ∈ Nu.erase v, (1 : ℕ) := by simp
      _ ≤ ∑ i ∈ Nu.erase v, ∑ j ∈ Nv, if G.Adj i j then (1 : ℕ) else 0 := by
          apply sum_le_sum
          intro i hi
          have hiu : G.Adj i u := ((G.mem_neighborFinset u i).mp (mem_of_mem_erase hi)).symm
          calc (1 : ℕ) = if G.Adj i u then (1 : ℕ) else 0 := (if_pos hiu).symm
            _ ≤ ∑ j ∈ Nv, if G.Adj i j then (1 : ℕ) else 0 :=
                single_le_sum (f := fun j => if G.Adj i j then (1 : ℕ) else 0)
                  (fun _ _ => Nat.zero_le _) huNv
  have hdu_pos : 1 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_pos.mpr ⟨v, hvNu⟩
  dsimp only [Nu, Nv] at h1 hrow_v hcol_u
  omega

private lemma exists_deg_le_eight (G : SimpleGraph (Fin 22)) (tri : G.CliqueFree 3)
    (hnonbip : ∀ c : Fin 22 → Bool, 0 < ∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) :
    ∃ v : Fin 22, G.degree v ≤ 8 := by
  by_contra hall
  push Not at hall
  have hmin : 8 < G.minDegree := by
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    have := hall v
    omega
  obtain ⟨paint⟩ := colorable_of_cliqueFree_lt_minDegree (G := G) (r := 2) tri
    (by simpa using hmin)
  let b := (Fintype.equivFin Bool).symm
  have hzero : (∑ i, ∑ j, if G.Adj i j ∧ b (paint i) = b (paint j) then (1 : ℕ) else 0) = 0 :=
    sum_eq_zero fun i _ => sum_eq_zero fun j _ => if_neg fun h =>
      paint.valid h.1 (b.injective h.2)
  have hpos := hnonbip (fun i => b (paint i))
  omega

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

private lemma fin4_bipartite (G : SimpleGraph (Fin 22)) (tri : G.CliqueFree 3)
    (R : Finset (Fin 22)) (hR : R.card = 4) :
    ∃ f : Fin 22 → Bool, ∀ i ∈ R, ∀ j ∈ R, G.Adj i j → f i ≠ f j := by
  let e : Fin 4 ≃ R := (Fintype.equivFinOfCardEq (by simpa using hR : Fintype.card R = 4)).symm
  let g (a b : Fin 4) : Bool := decide (G.Adj (e a).1 (e b).1)
  let adj : Fin 4 → Fin 4 → Bool := fun i j =>
    match i.val, j.val with
    | 0, 1 | 1, 0 => g 0 1 | 0, 2 | 2, 0 => g 0 2 | 0, 3 | 3, 0 => g 0 3
    | 1, 2 | 2, 1 => g 1 2 | 1, 3 | 3, 1 => g 1 3 | 2, 3 | 3, 2 => g 2 3
    | _, _ => false
  have hmatch (a b : Fin 4) : adj a b = g a b := by
    fin_cases a <;> fin_cases b <;> dsimp only [adj, g] <;>
      first
      | rfl
      | exact (decide_eq_false (G.loopless.irrefl _)).symm
      | exact decide_eq_decide.mpr (G.adj_comm _ _)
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

private lemma mono_from_nbhd_split (G : SimpleGraph (Fin 22)) (tri : G.CliqueFree 3)
    {u v : Fin 22} (uv : G.Adj u v) (c : Fin 22 → Bool)
    (hNu : ∀ x ∈ G.neighborFinset u, c x = true)
    (hNv : ∀ x ∈ G.neighborFinset v, c x = false) :
    let Nu := G.neighborFinset u
    let Nv := G.neighborFinset v
    let R := (Nu ∪ Nv)ᶜ
    (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
      (∑ i ∈ R, ∑ j ∈ R, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) +
      2 * (∑ i ∈ R, if c i = true then (Nu.filter (G.Adj i)).card else (Nv.filter (G.Adj i)).card) := by
  intro Nu Nv R
  have disj : Disjoint Nu Nv := disjoint_left.mpr fun i hi1 hi2 =>
    tri _ (is3Clique_triple_iff.mpr ⟨uv, (G.mem_neighborFinset u i).mp hi1,
      (G.mem_neighborFinset v i).mp hi2⟩)
  have hsplit_sum : ∀ f : Fin 22 → ℕ,
      (∑ i : Fin 22, f i) = (∑ i ∈ Nu, f i) + (∑ i ∈ Nv, f i) + (∑ i ∈ R, f i) := by
    intro f
    have h1 : (∑ i : Fin 22, f i) = (∑ i ∈ Nu ∪ Nv, f i) + ∑ i ∈ R, f i := by
      rw [← sum_union disjoint_compl_right, union_compl]
    rw [h1, sum_union disj]
  have hNu_row : ∀ i ∈ Nu,
      (∑ j : Fin 22, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
      ∑ j ∈ R, if G.Adj i j ∧ c j = true then (1 : ℕ) else 0 := by
    intro i hi
    rw [hsplit_sum]
    have h1 : (∑ j ∈ Nu, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun j hj => if_neg fun h =>
        tri _ (is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset u i).mp hi,
          (G.mem_neighborFinset u j).mp hj, h.1⟩)
    have h2 : (∑ j ∈ Nv, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun j hj => if_neg fun h => by
        rw [hNu i hi, hNv j hj] at h; exact Bool.noConfusion h.2
    have h3 : (∑ j ∈ R, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
        ∑ j ∈ R, if G.Adj i j ∧ c j = true then (1 : ℕ) else 0 :=
      sum_congr rfl fun j _ => by
        rw [hNu i hi]; by_cases h : G.Adj i j <;> cases c j <;> simp [h]
    rw [h1, h2, h3]; omega
  have hNv_row : ∀ i ∈ Nv,
      (∑ j : Fin 22, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
      ∑ j ∈ R, if G.Adj i j ∧ c j = false then (1 : ℕ) else 0 := by
    intro i hi
    rw [hsplit_sum]
    have h1 : (∑ j ∈ Nu, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun j hj => if_neg fun h => by
        rw [hNv i hi, hNu j hj] at h; exact Bool.noConfusion h.2
    have h2 : (∑ j ∈ Nv, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun j hj => if_neg fun h =>
        tri _ (is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset v i).mp hi,
          (G.mem_neighborFinset v j).mp hj, h.1⟩)
    have h3 : (∑ j ∈ R, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
        ∑ j ∈ R, if G.Adj i j ∧ c j = false then (1 : ℕ) else 0 :=
      sum_congr rfl fun j _ => by
        rw [hNv i hi]; by_cases h : G.Adj i j <;> cases c j <;> simp [h]
    rw [h1, h2, h3]; omega
  have hR_row : ∀ i ∈ R,
      (∑ j : Fin 22, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) =
      (if c i = true then (Nu.filter (G.Adj i)).card else (Nv.filter (G.Adj i)).card) +
      (∑ j ∈ R, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) := by
    intro i _
    rw [hsplit_sum]
    cases hci : c i
    · have h1 : (∑ j ∈ Nu, if G.Adj i j ∧ false = c j then (1 : ℕ) else 0) = 0 :=
        sum_eq_zero fun j hj => if_neg fun h => by rw [hNu j hj] at h; exact Bool.noConfusion h.2
      have h2 : (∑ j ∈ Nv, if G.Adj i j ∧ false = c j then (1 : ℕ) else 0) =
          (Nv.filter (G.Adj i)).card := by
        rw [card_filter]
        exact sum_congr rfl fun j hj => by rw [hNv j hj]; simp
      simp only [h1, h2, Bool.false_eq_true, if_false]; omega
    · have h1 : (∑ j ∈ Nu, if G.Adj i j ∧ true = c j then (1 : ℕ) else 0) =
          (Nu.filter (G.Adj i)).card := by
        rw [card_filter]
        exact sum_congr rfl fun j hj => by rw [hNu j hj]; simp
      have h2 : (∑ j ∈ Nv, if G.Adj i j ∧ true = c j then (1 : ℕ) else 0) = 0 :=
        sum_eq_zero fun j hj => if_neg fun h => by rw [hNv j hj] at h; exact Bool.noConfusion h.2
      simp only [h1, h2, if_true]; omega
  rw [hsplit_sum]
  rw [sum_congr rfl hNu_row, sum_congr rfl hNv_row, sum_congr rfl hR_row, sum_add_distrib]
  have hNu_sw : (∑ i ∈ Nu, ∑ j ∈ R, if G.Adj i j ∧ c j = true then (1 : ℕ) else 0) =
      ∑ j ∈ R, if c j = true then (Nu.filter (G.Adj j)).card else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    cases hcj : c j
    · simp
    · simp only [if_true, card_filter]
      exact sum_congr rfl fun i _ => by rw [G.adj_comm i j]; simp
  have hNv_sw : (∑ i ∈ Nv, ∑ j ∈ R, if G.Adj i j ∧ c j = false then (1 : ℕ) else 0) =
      ∑ j ∈ R, if c j = true then 0 else (Nv.filter (G.Adj j)).card := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    cases hcj : c j
    · simp only [Bool.false_eq_true, if_false, card_filter]
      exact sum_congr rfl fun i _ => by rw [G.adj_comm i j]; simp
    · simp
  have hcomb : (∑ j ∈ R, if c j = true then (Nu.filter (G.Adj j)).card else 0) +
      (∑ j ∈ R, if c j = true then 0 else (Nv.filter (G.Adj j)).card) =
      ∑ j ∈ R, if c j = true then (Nu.filter (G.Adj j)).card else (Nv.filter (G.Adj j)).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by cases c j <;> simp
  rw [hNu_sw, hNv_sw]
  omega

private lemma adj_deg9_cut (G : SimpleGraph (Fin 22)) (tri : G.CliqueFree 3)
    (hdeg9 : ∀ x, G.degree x ≤ 9) {u v : Fin 22} (uv : G.Adj u v)
    (hu : G.degree u = 9) (hv : G.degree v = 9) :
    ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 34 := by
  let Nu := G.neighborFinset u
  let Nv := G.neighborFinset v
  let R := (Nu ∪ Nv)ᶜ
  have disj : Disjoint Nu Nv := disjoint_left.mpr fun i hi1 hi2 =>
    tri _ (is3Clique_triple_iff.mpr ⟨uv, (G.mem_neighborFinset u i).mp hi1,
      (G.mem_neighborFinset v i).mp hi2⟩)
  have hRcard : R.card = 4 := by
    have hU : (Nu ∪ Nv).card = 18 := by
      rw [card_union_of_disjoint disj, G.card_neighborFinset_eq_degree,
        G.card_neighborFinset_eq_degree, hu, hv]
    dsimp [R]
    rw [card_compl, Fintype.card_fin, hU]
  let a (i : Fin 22) : ℕ := (Nu.filter (G.Adj i)).card
  let b (i : Fin 22) : ℕ := (Nv.filter (G.Adj i)).card
  let dR (i : Fin 22) : ℕ := (R.filter (G.Adj i)).card
  have hsplit : ∀ i : Fin 22, a i + b i + dR i = G.degree i := by
    intro i
    dsimp only [a, b, dR]
    rw [card_filter, card_filter, card_filter, ← degree_sum_eq]
    have h1 : (∑ j : Fin 22, if G.Adj i j then (1 : ℕ) else 0) =
        (∑ j ∈ Nu ∪ Nv, if G.Adj i j then (1 : ℕ) else 0) +
        ∑ j ∈ R, if G.Adj i j then (1 : ℕ) else 0 := by
      rw [← sum_union disjoint_compl_right, union_compl]
    rw [h1, sum_union disj]
  let eR : ℕ := ∑ i ∈ R, dR i
  have heR_eq : eR = ∑ i ∈ R, ∑ j ∈ R, if G.Adj i j then (1 : ℕ) else 0 :=
    sum_congr rfl fun i _ => by simp only [dR, card_filter]
  by_cases h0 : eR = 0
  · let c : Fin 22 → Bool := fun x =>
      if x ∈ Nu then true else if x ∈ Nv then false else decide (a x ≤ b x)
    have hNu : ∀ x ∈ Nu, c x = true := fun x hx => by simp [c, hx]
    have hNv : ∀ x ∈ Nv, c x = false := fun x hx => by
      have hx' : x ∉ Nu := fun h => disjoint_left.mp disj h hx
      simp [c, hx, hx']
    have hmono := mono_from_nbhd_split G tri uv c hNu hNv
    dsimp only at hmono
    have hR0 : (∑ i ∈ R, ∑ j ∈ R, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) = 0 := by
      have hle : (∑ i ∈ R, ∑ j ∈ R, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ eR := by
        rw [heR_eq]
        exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
          by_cases h : G.Adj i j <;> by_cases hc : c i = c j <;> simp [h, hc]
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
    · obtain ⟨f, hf⟩ := fin4_bipartite G tri R hRcard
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
      have hm1 := mono_from_nbhd_split G tri uv c1 hNu1 hNv1
      have hm2 := mono_from_nbhd_split G tri uv c2 hNu2 hNv2
      dsimp only at hm1 hm2
      have hR1 : (∑ i ∈ R, ∑ j ∈ R, if G.Adj i j ∧ c1 i = c1 j then (1 : ℕ) else 0) = 0 := by
        apply sum_eq_zero; intro i hi; apply sum_eq_zero; intro j hj; rw [if_neg]
        rintro ⟨hij, heq⟩
        have hi1 : i ∉ Nu := fun h => (mem_compl.mp hi) (mem_union_left Nv h)
        have hi2 : i ∉ Nv := fun h => (mem_compl.mp hi) (mem_union_right Nu h)
        have hj1 : j ∉ Nu := fun h => (mem_compl.mp hj) (mem_union_left Nv h)
        have hj2 : j ∉ Nv := fun h => (mem_compl.mp hj) (mem_union_right Nu h)
        simp only [c1, if_neg hi1, if_neg hi2, if_neg hj1, if_neg hj2] at heq
        exact hf i hi j hj hij heq
      have hR2 : (∑ i ∈ R, ∑ j ∈ R, if G.Adj i j ∧ c2 i = c2 j then (1 : ℕ) else 0) = 0 := by
        apply sum_eq_zero; intro i hi; apply sum_eq_zero; intro j hj; rw [if_neg]
        rintro ⟨hij, heq⟩
        have hi1 : i ∉ Nu := fun h => (mem_compl.mp hi) (mem_union_left Nv h)
        have hi2 : i ∉ Nv := fun h => (mem_compl.mp hi) (mem_union_right Nu h)
        have hj1 : j ∉ Nu := fun h => (mem_compl.mp hj) (mem_union_left Nv h)
        have hj2 : j ∉ Nv := fun h => (mem_compl.mp hj) (mem_union_right Nu h)
        simp only [c2, if_neg hi1, if_neg hi2, if_neg hj1, if_neg hj2] at heq
        exact hf i hi j hj hij (Bool.not_inj heq)
      have hsum_cross :
          (∑ i ∈ R, if c1 i = true then a i else b i) +
          (∑ i ∈ R, if c2 i = true then a i else b i) ≤ 32 := by
        rw [← sum_add_distrib]
        have htot : (∑ i ∈ R, (a i + b i)) + eR ≤ 36 := by
          dsimp only [eR]
          rw [← sum_add_distrib]
          calc ∑ i ∈ R, (a i + b i + dR i)
              = ∑ i ∈ R, G.degree i := sum_congr rfl fun i _ => hsplit i
            _ ≤ ∑ _i ∈ R, (9 : ℕ) := sum_le_sum fun i _ => hdeg9 i
            _ = 36 := by simp [hRcard]
        have heq_sum : (∑ i ∈ R, ((if c1 i = true then a i else b i) +
            (if c2 i = true then a i else b i))) = ∑ i ∈ R, (a i + b i) := by
          apply sum_congr rfl
          intro i hi
          have hi1 : i ∉ Nu := fun h => (mem_compl.mp hi) (mem_union_left Nv h)
          have hi2 : i ∉ Nv := fun h => (mem_compl.mp hi) (mem_union_right Nu h)
          simp only [c1, c2, if_neg hi1, if_neg hi2]
          cases f i <;> (simp; try omega)
        omega
      by_cases hle1 : (∑ i ∈ R, if c1 i = true then a i else b i) ≤ 16
      · refine ⟨c1, ?_⟩
        rw [hm1]; dsimp only [Nu, Nv, R, a, b] at hR1 hle1; omega
      · refine ⟨c2, ?_⟩
        rw [hm2]; dsimp only [Nu, Nv, R, a, b] at hR2 hsum_cross hle1; omega
    · have hex : ∃ x ∈ R, ∃ y ∈ R, G.Adj x y := by
        by_contra hno
        push Not at hno
        have hz : eR = 0 := by
          rw [heR_eq]
          exact sum_eq_zero fun i hi => sum_eq_zero fun j hj => if_neg (hno i hi j hj)
        exact h0 hz
      obtain ⟨x, hxR, y, hyR, hxy⟩ := hex
      have hne : x ≠ y := G.ne_of_adj hxy
      have hunique : ∀ i ∈ R, ∀ j ∈ R, G.Adj i j → (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
        intro i hi j hj hij
        by_contra hother
        have hnot1 : ¬ (i = x ∧ j = y) := fun h => hother (Or.inl h)
        have hnot2 : ¬ (i = y ∧ j = x) := fun h => hother (Or.inr h)
        have hne_ij : i ≠ j := G.ne_of_adj hij
        let pairs : Finset (Fin 22 × Fin 22) := {(x, y), (y, x), (i, j), (j, i)}
        have hp_card : pairs.card = 4 := by
          have h1 : (x, y) ∉ ({(y, x), (i, j), (j, i)} : Finset _) := by
            simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]
            exact ⟨fun h => hne h.1, fun h => hnot1 ⟨h.1.symm, h.2.symm⟩,
              fun h => hnot2 ⟨h.2.symm, h.1.symm⟩⟩
          have h2 : (y, x) ∉ ({(i, j), (j, i)} : Finset _) := by
            simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or]
            exact ⟨fun h => hnot2 ⟨h.1.symm, h.2.symm⟩, fun h => hnot1 ⟨h.2.symm, h.1.symm⟩⟩
          have h3 : (i, j) ∉ ({(j, i)} : Finset _) := by
            simp only [mem_singleton, Prod.mk.injEq]
            exact fun h => hne_ij h.1
          simp only [pairs, card_insert_of_notMem h1, card_insert_of_notMem h2,
            card_insert_of_notMem h3, card_singleton]
        have hsub : pairs ⊆ (R ×ˢ R).filter (fun p => G.Adj p.1 p.2) := by
          intro p hp
          simp only [pairs, mem_insert, mem_singleton] at hp
          simp only [mem_filter, mem_product]
          rcases hp with rfl | rfl | rfl | rfl
          · exact ⟨⟨hxR, hyR⟩, hxy⟩
          · exact ⟨⟨hyR, hxR⟩, hxy.symm⟩
          · exact ⟨⟨hi, hj⟩, hij⟩
          · exact ⟨⟨hj, hi⟩, hij.symm⟩
        have hcard_eq : ((R ×ˢ R).filter (fun p => G.Adj p.1 p.2)).card = eR := by
          rw [card_filter, sum_product, heR_eq]
        have hle4 : 4 ≤ eR := by
          rw [← hcard_eq, ← hp_card]
          exact card_le_card hsub
        exact h4 hle4
      have hdx : 1 ≤ dR x := by
        dsimp [dR]; exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hyR, hxy⟩⟩
      have hdy : 1 ≤ dR y := by
        dsimp [dR]; exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hxR, hxy.symm⟩⟩
      let pick : Bool := decide (a x + b y ≤ b x + a y)
      let c : Fin 22 → Bool := fun z =>
        if z ∈ Nu then true else if z ∈ Nv then false
        else if z = x then pick
        else if z = y then !pick
        else decide (a z ≤ b z)
      have hNu : ∀ z ∈ Nu, c z = true := fun z hz => by simp [c, hz]
      have hNv : ∀ z ∈ Nv, c z = false := fun z hz => by
        have hz' : z ∉ Nu := fun h => disjoint_left.mp disj h hz
        simp [c, hz, hz']
      have hxNu : x ∉ Nu := fun h => (mem_compl.mp hxR) (mem_union_left Nv h)
      have hxNv : x ∉ Nv := fun h => (mem_compl.mp hxR) (mem_union_right Nu h)
      have hyNu : y ∉ Nu := fun h => (mem_compl.mp hyR) (mem_union_left Nv h)
      have hyNv : y ∉ Nv := fun h => (mem_compl.mp hyR) (mem_union_right Nu h)
      have hcx : c x = pick := by simp [c, hxNu, hxNv]
      have hcy : c y = !pick := by simp [c, hyNu, hyNv, hne.symm]
      have hR0 : (∑ i ∈ R, ∑ j ∈ R, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) = 0 := by
        apply sum_eq_zero; intro i hi; apply sum_eq_zero; intro j hj; rw [if_neg]
        rintro ⟨hij, heq⟩
        rcases hunique i hi j hj hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hcx, hcy] at heq; cases pick <;> simp at heq
        · rw [hcx, hcy] at heq; cases pick <;> simp at heq
      have hxy_cost :
          (if c x = true then a x else b x) + (if c y = true then a y else b y) ≤ 8 := by
        have hax := hsplit x; have hay := hsplit y
        have hd9x := hdeg9 x; have hd9y := hdeg9 y
        rw [hcx, hcy]
        dsimp [pick]
        by_cases hp : a x + b y ≤ b x + a y <;> simp [hp] <;> omega
      let R' := (R.erase x).erase y
      have hy_er : y ∈ R.erase x := mem_erase.mpr ⟨hne.symm, hyR⟩
      have hR'card : R'.card = 2 := by
        dsimp [R']; rw [card_erase_of_mem hy_er, card_erase_of_mem hxR, hRcard]
      have hR_sum : (∑ i ∈ R, if c i = true then a i else b i) =
          (if c x = true then a x else b x) + (if c y = true then a y else b y) +
          ∑ i ∈ R', if c i = true then a i else b i := by
        rw [← add_sum_erase R _ hxR, ← add_sum_erase (R.erase x) _ hy_er]
        dsimp [R']; omega
      have hR'_cost : (∑ i ∈ R', if c i = true then a i else b i) ≤ 8 := by
        calc (∑ i ∈ R', if c i = true then a i else b i)
            ≤ ∑ _i ∈ R', (4 : ℕ) := by
              apply sum_le_sum
              intro i hi
              have hiy : i ≠ y := (mem_erase.mp hi).1
              have hi' : i ∈ R.erase x := (mem_erase.mp hi).2
              have hix : i ≠ x := (mem_erase.mp hi').1
              have hiR : i ∈ R := (mem_erase.mp hi').2
              have hiNu : i ∉ Nu := fun h => (mem_compl.mp hiR) (mem_union_left Nv h)
              have hiNv : i ∉ Nv := fun h => (mem_compl.mp hiR) (mem_union_right Nu h)
              have hci : c i = decide (a i ≤ b i) := by simp [c, hiNu, hiNv, hix, hiy]
              have hd := hsplit i; have hd9 := hdeg9 i
              rw [hci]; by_cases hab : a i ≤ b i <;> simp [hab] <;> omega
          _ = 8 := by simp [hR'card]
      have hmono := mono_from_nbhd_split G tri uv c hNu hNv
      dsimp only at hmono
      refine ⟨c, ?_⟩
      rw [hmono]
      dsimp only [Nu, Nv, R, a, b] at hR0 hR_sum hxy_cost hR'_cost
      omega

private lemma common_invariants (G : SimpleGraph (Fin 22))
    (hmax : Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G)
    (hbad : ∀ c : Fin 22 → Bool, 34 < ∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) :
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) ∧
    (∃ v, G.degree v ≤ 8) ∧
    (∀ v, 2 ≤ G.degree v ∧ G.degree v ≤ 12) ∧
    (∀ I : Finset (Fin 22), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 13) ∧
    (∀ v, (∑ i ∈ G.neighborFinset v, G.degree i) + 18 ≤ G.edgeFinset.card) ∧
    (∀ u v, G.Adj u v →
      (∑ i ∈ G.neighborFinset u, ∑ j ∈ G.neighborFinset v, if G.Adj i j then (1 : ℕ) else 0) + 36 ≤
        G.edgeFinset.card) ∧
    (45 ≤ G.edgeFinset.card ∧ G.edgeFinset.card ≤ 103) := by
  have tri : G.CliqueFree 3 := hmax.prop
  have hdiam := diam_le_two G hmax
  have hmin8 : ∃ v, G.degree v ≤ 8 := exists_deg_le_eight G tri fun c => by have := hbad c; omega
  have hmax12 : ∀ v, G.degree v ≤ 12 := by
    intro v
    by_contra hgt
    have hm := nbhd_mantel_cut G tri v
    dsimp only at hm
    have hc := hbad (fun i => decide (i ∈ G.neighborFinset v))
    obtain ⟨m, hev⟩ := mono_even G (fun i => decide (i ∈ G.neighborFinset v))
    have hsq : (21 - G.degree v) ^ 2 ≤ 64 := by
      have : 21 - G.degree v ≤ 8 := by omega
      nlinarith
    omega
  have hdeg2 : ∀ v, 2 ≤ G.degree v := by
    intro v
    have h21 := nbhd_deg_sum_ge G hdiam v
    have hle : (∑ i ∈ G.neighborFinset v, G.degree i) ≤ 12 * G.degree v := by
      calc (∑ i ∈ G.neighborFinset v, G.degree i)
          ≤ ∑ _i ∈ G.neighborFinset v, (12 : ℕ) := sum_le_sum fun i _ => hmax12 i
        _ = 12 * G.degree v := by
            rw [sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree]; ring
    omega
  have halph : ∀ I : Finset (Fin 22), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 13 := by
    intro I hI
    by_contra hgt
    have hm := mono_of_indep_eq_compl G I hI
    dsimp only at hm
    have hman := mantel_vol G tri Iᶜ
    have hIc : Iᶜ.card ≤ 8 := by rw [card_compl, Fintype.card_fin]; omega
    have hsq : Iᶜ.card ^ 2 ≤ 64 := by nlinarith
    have hc := hbad (fun i => decide (i ∈ I))
    obtain ⟨m, hev⟩ := mono_even G (fun i => decide (i ∈ I))
    omega
  have hroot : ∀ v, (∑ i ∈ G.neighborFinset v, G.degree i) + 18 ≤ G.edgeFinset.card := by
    intro v
    have hind : ∀ a ∈ G.neighborFinset v, ∀ b ∈ G.neighborFinset v, ¬ G.Adj a b :=
      fun a ha b hb hab => tri _ (is3Clique_triple_iff.mpr
        ⟨(G.mem_neighborFinset v a).mp ha, (G.mem_neighborFinset v b).mp hb, hab⟩)
    have hm := mono_of_indep G (G.neighborFinset v) hind
    dsimp only at hm
    have hc := hbad (fun i => decide (i ∈ G.neighborFinset v))
    omega
  have hedge : ∀ u v, G.Adj u v →
      (∑ i ∈ G.neighborFinset u, ∑ j ∈ G.neighborFinset v, if G.Adj i j then (1 : ℕ) else 0) + 36 ≤
        G.edgeFinset.card := by
    intro u v huv
    obtain ⟨c, hc⟩ := edge_nbhd_cut G tri huv
    have hb := hbad c
    obtain ⟨m, hm⟩ := mono_even G c
    omega
  obtain ⟨u, _, hu_max⟩ := exists_max_image (univ : Finset (Fin 22)) (fun w => G.degree w) univ_nonempty
  have hu_ge : ∀ w : Fin 22, G.degree w ≤ G.degree u := fun w => hu_max w (mem_univ w)
  have hE_le : G.edgeFinset.card ≤ 103 := by
    let Nu := G.neighborFinset u
    have htot : 2 * G.edgeFinset.card =
        (∑ i ∈ Nu, G.degree i) + (∑ i ∈ Nuᶜ, G.degree i) := by
      rw [← sum_union disjoint_compl_right, union_compl, G.sum_degrees_eq_twice_card_edges]
    have hC : (∑ i ∈ Nuᶜ, G.degree i) ≤ (22 - G.degree u) * G.degree u := by
      calc (∑ i ∈ Nuᶜ, G.degree i)
          ≤ ∑ _i ∈ Nuᶜ, G.degree u := sum_le_sum fun i _ => hu_ge i
        _ = Nuᶜ.card * G.degree u := by rw [sum_const, smul_eq_mul]
        _ = (22 - G.degree u) * G.degree u := by
            rw [card_compl, Fintype.card_fin, G.card_neighborFinset_eq_degree]
    have hru := hroot u
    have hdu12 := hmax12 u
    have hquad : (22 - G.degree u) * G.degree u ≤ 121 := by
      have hle22 : G.degree u ≤ 22 := by omega
      zify [hle22]
      nlinarith [sq_nonneg ((G.degree u : ℤ) - 11)]
    dsimp only [Nu] at htot hC
    omega
  have hE_ge : 45 ≤ G.edgeFinset.card := by
    have h21 := nbhd_deg_sum_ge G hdiam u
    have hdu_pos : (G.neighborFinset u).Nonempty := by
      rw [← card_pos, G.card_neighborFinset_eq_degree]; have := hdeg2 u; omega
    obtain ⟨v, hvNu, hv_max⟩ := exists_max_image (G.neighborFinset u) (fun w => G.degree w) hdu_pos
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp hvNu
    have hsum_le : (∑ i ∈ G.neighborFinset u, G.degree i) ≤ G.degree u * G.degree v := by
      calc (∑ i ∈ G.neighborFinset u, G.degree i)
          ≤ ∑ _i ∈ G.neighborFinset u, G.degree v := sum_le_sum fun i hi => hv_max i hi
        _ = G.degree u * G.degree v := by
            rw [sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree]
    have hdv_le : G.degree v ≤ G.degree u := hu_ge v
    have hdu12 := hmax12 u
    have h10 : 10 ≤ G.degree u + G.degree v := by
      have hprod : 21 ≤ G.degree u * G.degree v := h21.trans hsum_le
      nlinarith
    have hge := edge_nbhd_ge_deg G huv
    have hed := hedge u v huv
    omega
  exact ⟨hdiam, hmin8, fun v => ⟨hdeg2 v, hmax12 v⟩, halph, hroot, hedge, hE_ge, hE_le⟩

private lemma deg9_tight (G : SimpleGraph (Fin 22)) (tri : G.CliqueFree 3)
    (hdeg9 : ∀ v, G.degree v ≤ 9)
    (hbad : ∀ c : Fin 22 → Bool, 34 < ∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) :
    (∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 17) ∧
    (univ.filter (fun i : Fin 22 => G.degree i = 9)).card ≤ 8 ∧
    G.edgeFinset.card ≤ 92 := by
  have hind9 : ∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 17 := by
    intro u v huv
    have hdu := hdeg9 u
    have hdv := hdeg9 v
    by_contra h18
    obtain ⟨c, hc⟩ := adj_deg9_cut G tri hdeg9 huv (by omega) (by omega)
    exact (not_le_of_gt (hbad c)) hc
  let V9 := univ.filter (fun i : Fin 22 => G.degree i = 9)
  have hV9_ind : ∀ u ∈ V9, ∀ v ∈ V9, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hdu : G.degree u = 9 := (mem_filter.mp hu).2
    have hdv : G.degree v = 9 := (mem_filter.mp hv).2
    have := hind9 u v huv
    omega
  have hcut := mono_of_indep G V9 hV9_ind
  dsimp only at hcut
  have hsumV9 : (∑ i ∈ V9, G.degree i) = 9 * V9.card := by
    calc (∑ i ∈ V9, G.degree i) = ∑ _i ∈ V9, (9 : ℕ) :=
          sum_congr rfl fun i hi => (mem_filter.mp hi).2
      _ = 9 * V9.card := by rw [sum_const, smul_eq_mul]; ring
  have hcb := hbad (fun i => decide (i ∈ V9))
  have hE_ge : 9 * V9.card + 18 ≤ G.edgeFinset.card := by omega
  have htot : 2 * G.edgeFinset.card ≤ 176 + V9.card := by
    have h1 : 2 * G.edgeFinset.card =
        (∑ i ∈ V9, G.degree i) + (∑ i ∈ V9ᶜ, G.degree i) := by
      rw [← sum_union disjoint_compl_right, union_compl, G.sum_degrees_eq_twice_card_edges]
    have h2 : (∑ i ∈ V9ᶜ, G.degree i) ≤ 8 * V9ᶜ.card := by
      calc (∑ i ∈ V9ᶜ, G.degree i)
          ≤ ∑ _i ∈ V9ᶜ, (8 : ℕ) := sum_le_sum fun i hi => by
            have hne9 : G.degree i ≠ 9 := by
              intro h; exact (mem_compl.mp hi) (mem_filter.mpr ⟨mem_univ i, h⟩)
            have := hdeg9 i
            omega
        _ = 8 * V9ᶜ.card := by rw [sum_const, smul_eq_mul]; ring
    have h3 : V9ᶜ.card = 22 - V9.card := by rw [card_compl, Fintype.card_fin]
    have h4 : V9.card ≤ 22 := by
      calc V9.card ≤ (univ : Finset (Fin 22)).card := card_le_univ _
        _ = 22 := Fintype.card_fin 22
    omega
  dsimp only [V9] at hE_ge htot
  refine ⟨hind9, ?_, ?_⟩ <;> omega

/-- Low maximum-degree regime (`Δ(G) ≤ 8`, forcing `45 ≤ |E(G)| ≤ 88`). -/
def H1 : Prop := ∀ G : SimpleGraph (Fin 22),
  Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G →
  13 ≤ (univ.image (fun i => G.neighborFinset i)).card →
  (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
  45 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 88 →
  (∀ v, 2 ≤ G.degree v ∧ G.degree v ≤ 8) →
  (∀ I : Finset (Fin 22), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 13) →
  (∀ v, (∑ i ∈ G.neighborFinset v, G.degree i) + 18 ≤ G.edgeFinset.card) →
  (∀ u v, G.Adj u v →
    (∑ i ∈ G.neighborFinset u, ∑ j ∈ G.neighborFinset v, if G.Adj i j then (1 : ℕ) else 0) + 36 ≤
      G.edgeFinset.card) →
  ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 34

/-- Exact maximum-degree-9 regime (`Δ(G) = 9`, forcing `V_9` independent, `|V_9| ≤ 8`, `|E| ≤ 92`). -/
def H2 : Prop := ∀ G : SimpleGraph (Fin 22),
  Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G →
  13 ≤ (univ.image (fun i => G.neighborFinset i)).card →
  (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
  45 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 92 →
  (∀ v, 2 ≤ G.degree v ∧ G.degree v ≤ 9) → (∃ v, G.degree v = 9) →
  (∀ u v, G.Adj u v → G.degree u + G.degree v ≤ 17) →
  (univ.filter (fun i : Fin 22 => G.degree i = 9)).card ≤ 8 →
  (∀ I : Finset (Fin 22), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 13) →
  (∀ v, (∑ i ∈ G.neighborFinset v, G.degree i) + 18 ≤ G.edgeFinset.card) →
  (∀ u v, G.Adj u v →
    (∑ i ∈ G.neighborFinset u, ∑ j ∈ G.neighborFinset v, if G.Adj i j then (1 : ℕ) else 0) + 36 ≤
      G.edgeFinset.card) →
  ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 34

/-- High maximum-degree regime (`10 ≤ Δ(G) ≤ 12`, forcing `45 ≤ |E(G)| ≤ 103`, `δ(G) ≤ 8`). -/
def H3 : Prop := ∀ G : SimpleGraph (Fin 22),
  Maximal (fun K : SimpleGraph (Fin 22) => K.CliqueFree 3) G →
  13 ≤ (univ.image (fun i => G.neighborFinset i)).card →
  (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
  45 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 103 →
  (∃ v, G.degree v ≤ 8) → (∃ v, 10 ≤ G.degree v) →
  (∀ v, 2 ≤ G.degree v ∧ G.degree v ≤ 12) →
  (∀ I : Finset (Fin 22), (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 13) →
  (∀ v, (∑ i ∈ G.neighborFinset v, G.degree i) + 18 ≤ G.edgeFinset.card) →
  (∀ u v, G.Adj u v →
    (∑ i ∈ G.neighborFinset u, ∑ j ∈ G.neighborFinset v, if G.Adj i j then (1 : ℕ) else 0) + 36 ≤
      G.edgeFinset.card) →
  ∃ c : Fin 22 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 34

theorem main : H1 → H2 → H3 → OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R1.H3 := by
  intro h1 h2 h3 G hmax
  dsimp only
  intro _ hq
  by_contra hbad
  push Not at hbad
  obtain ⟨hdiam, hmin8, hdeg, halph, hroot, hedge, hE45, hE103⟩ := common_invariants G hmax hbad
  by_cases hle8 : ∀ v : Fin 22, G.degree v ≤ 8
  · have hE88 : G.edgeFinset.card ≤ 88 := by
      have hsum : 2 * G.edgeFinset.card ≤ 176 := by
        calc 2 * G.edgeFinset.card = ∑ i : Fin 22, G.degree i := G.sum_degrees_eq_twice_card_edges.symm
          _ ≤ ∑ _i : Fin 22, (8 : ℕ) := sum_le_sum fun i _ => hle8 i
          _ = 176 := by simp
      omega
    obtain ⟨c, hc⟩ := h1 G hmax hq hdiam hE45 hE88 (fun v => ⟨(hdeg v).1, hle8 v⟩) halph hroot hedge
    exact (not_le_of_gt (hbad c)) hc
  · by_cases hle9 : ∀ v : Fin 22, G.degree v ≤ 9
    · have hex9 : ∃ v : Fin 22, G.degree v = 9 := by
        push Not at hle8
        obtain ⟨v, hv⟩ := hle8
        exact ⟨v, by have := hle9 v; omega⟩
      obtain ⟨hind9, hV9, hE92⟩ := deg9_tight G hmax.prop hle9 hbad
      obtain ⟨c, hc⟩ := h2 G hmax hq hdiam hE45 hE92 (fun v => ⟨(hdeg v).1, hle9 v⟩) hex9
        hind9 hV9 halph hroot hedge
      exact (not_le_of_gt (hbad c)) hc
    · have hex10 : ∃ v : Fin 22, 10 ≤ G.degree v := by
        push Not at hle9
        obtain ⟨v, hv⟩ := hle9
        exact ⟨v, by omega⟩
      obtain ⟨c, hc⟩ := h3 G hmax hq hdiam hE45 hE103 hmin8 hex10 hdeg halph hroot hedge
      exact (not_le_of_gt (hbad c)) hc

end OMA.R_Erdos23_erdos_23_variants_n5_R2_H2_R3_H1_R2_H2_R1_H3_R1
