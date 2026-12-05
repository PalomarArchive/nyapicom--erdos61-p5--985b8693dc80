module

public import Erdos61P5.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Tactic.IntervalCases

/-!
# Induced-H-free graphs: sparse sets, the density theorem and a Turán-type bound

Proof sketch (Erdős–Hajnal 1989, following Fox–Sudakov, "Induced Ramsey-type theorems",
arXiv:0706.4112, §2, but ending with a Turán-type bound instead of Erdős–Szemerédi).
Densities use ordered pairs: `pairs G S` = #{(x, y) ∈ S × S | G.Adj x y}, and
`Sparse G ε S` means `pairs G S ≤ ε · |S| (|S| - 1)`. Note pairs G S + pairs Gᶜ S = |S|(|S|-1).
(A) Bipartite lemma (FS Lemma 2.1 via Lemma 4.1): H on k ≥ 2 vertices, G with no induced H in
    S, |S| ≥ 2, 0 < ε ≤ 1/2: disjoint A, B ⊆ S with |A|, |B| ≥ ε^(k-1)|S|/k, and every a ∈ A has
    ≤ ε|B| neighbours in B in G, or every a ∈ A has ≤ ε|B| neighbours in B in Gᶜ.
    Proof: split S into k parts V_1..V_k; greedily pick v_1 ∈ V_1, …, shrinking V_j to the
    H-pattern neighbourhood of v_i (neighbours if ij ∈ H, non-neighbours otherwise), keeping a
    factor ε; if no v_i ∈ V_i works, pigeonhole over the k - i later parts gives A ⊆ V_i
    (≥ |V_i|/(k-i)) and B = some V_j; if no step fails, v_1..v_k is an induced H. (For |S| < k,
    singletons A = {a}, B = {b} work.)
(B) Averaging: a sparse set has a sparse subset of every smaller size (delete a vertex of
    maximum degree inside S: density does not increase).
(C) Recursion (FS Lemma 2.2): DensityProp (3ε₁/2) ε₂ δ₁ ∧ DensityProp ε₁ (3ε₂/2) δ₂ ⇒
    DensityProp ε₁ ε₂ ((min ε₁ ε₂ / 4)^k / k · min δ₁ δ₂). In S take A, B by (A) with ε/4;
    in the G-case find A' ⊆ A (dense in Gᶜ: done, or sparse 3ε₁/2) and trim it by (B) to the
    fixed size a = ⌈δ₁ L / 2⌉ (L = the lower bound of (A) on |A|, |B|) BEFORE choosing B₁ =
    {b ∈ B | ≤ (ε/2) a neighbours in A'} (|B₁| ≥ |B|/2), then B' ⊆ B₁ likewise (|B'| ≥ a),
    trimmed to size a; pairs(A' ∪ B') ≤ 3ε₁ a(a-1) + ε₁ a² ≤ ε₁ · 2a(2a - 1). The Gᶜ-case is
    the same for Gᶜ, Hᶜ (`freeOn_compl`).
(D) DensityProp ε₁ ε₂ 1 when ε₁ + ε₂ ≥ 1; iterating (C) N = 2⌈log(1/ε)/log(3/2)⌉ times gives
    DensityProp ε ε (((ε/4)^k/k)^N).
(E) Turán-type: a set T with pairs G T ≤ ε|T|(|T|-1) has an independent set of size
    ≥ |T| / (2(2ε|T| + 1)) (at most half of T has degree > 2ε|T| inside T; greedy on the rest).
(F) ε = exp(-a √(log n)) with a small in terms of k: |T| ≥ ((ε/4)^k/k)^N n ≥ √n, so a clique or an
    independent set of size ≥ min(√n, 1/ε)/2 ≥ exp(c √(log n)) for large n.

Written with Claude (Anthropic) in the Aquifer project (2026-12).
-/

@[expose] public section

open SimpleGraph Finset Real Filter
open scoped Classical

namespace Erdos61P5

variable {V : Type*} [Fintype V] [DecidableEq V] {α : Type*} [Fintype α] [DecidableEq α]

/-- Ordered pairs of adjacent vertices inside `S`. -/
noncomputable def pairs (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).card

/-- `S` has (ordered-pair) edge density at most `ε` in `G`. -/
def Sparse (G : SimpleGraph V) (ε : ℝ) (S : Finset V) : Prop :=
  (pairs G S : ℝ) ≤ ε * ((S.card : ℝ) * ((S.card : ℝ) - 1))

/-- `G` has no induced copy of `H` inside `S`. -/
def FreeOn (H : SimpleGraph α) (G : SimpleGraph V) (S : Finset V) : Prop :=
  ¬ ∃ g : α ↪ V, (∀ a, g a ∈ S) ∧ H = G.comap g

/-- Every `H`-free (inside `S`) graph has a subset of `S` of relative size `δ` that is sparse in
`G` (density `ε₁`) or in `Gᶜ` (density `ε₂`). -/
def DensityProp (V α : Type*) [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α]
    (ε₁ ε₂ δ : ℝ) : Prop :=
  ∀ (H : SimpleGraph α) (G : SimpleGraph V) (S : Finset V), FreeOn H G S →
    ∃ T ⊆ S, δ * S.card ≤ T.card ∧ (Sparse G ε₁ T ∨ Sparse Gᶜ ε₂ T)

/-! ### Section 1: basics -/

theorem FreeOn.mono {H : SimpleGraph α} {G : SimpleGraph V} {S T : Finset V} (h : FreeOn H G S)
    (hT : T ⊆ S) : FreeOn H G T := by
  rintro ⟨g, hg, hH⟩
  exact h ⟨g, fun a => hT (hg a), hH⟩

/-- Pulling back the complement along an embedding is the complement of the pullback. -/
theorem comap_compl_embedding (G : SimpleGraph V) (g : α ↪ V) :
    Gᶜ.comap g = (G.comap g)ᶜ := by
  ext a b
  simp [g.injective.ne_iff]

theorem freeOn_compl {H : SimpleGraph α} {G : SimpleGraph V} {S : Finset V} :
    FreeOn Hᶜ Gᶜ S ↔ FreeOn H G S := by
  unfold FreeOn
  simp only [comap_compl_embedding, compl_inj_iff]

theorem pairs_add_pairs_compl (G : SimpleGraph V) (S : Finset V) :
    pairs G S + pairs Gᶜ S = S.card * (S.card - 1) := by
  unfold pairs
  have hd : Disjoint ((S ×ˢ S).filter (fun p => G.Adj p.1 p.2))
      ((S ×ˢ S).filter (fun p => Gᶜ.Adj p.1 p.2)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [mem_filter] at h1 h2
    exact ((compl_adj G _ _).1 h2.2).2 h1.2
  have : (S ×ˢ S).filter (fun p => G.Adj p.1 p.2) ∪
      (S ×ˢ S).filter (fun p => Gᶜ.Adj p.1 p.2) = S.offDiag := by
    ext ⟨x, y⟩
    simp only [mem_union, mem_filter, mem_product, mem_offDiag, compl_adj]
    constructor
    · rintro (⟨⟨hx, hy⟩, h⟩ | ⟨⟨hx, hy⟩, hne, -⟩)
      · exact ⟨hx, hy, h.ne⟩
      · exact ⟨hx, hy, hne⟩
    · rintro ⟨hx, hy, hne⟩
      tauto
  have h := card_union_of_disjoint hd
  rw [this, offDiag_card] at h
  rw [Nat.mul_sub_one]
  convert h.symm

/-- A set with at most one element is sparse for every `ε`. -/
theorem sparse_of_card_le_one {G : SimpleGraph V} {ε : ℝ} {T : Finset V} (hT : T.card ≤ 1) :
    Sparse G ε T := by
  unfold Sparse pairs
  have h0 : ((T ×ˢ T).filter (fun p => G.Adj p.1 p.2)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨x, y⟩ hp
    rw [mem_product] at hp
    rw [card_le_one.1 hT x hp.1 y hp.2]
    exact G.irrefl
  rw [h0]
  interval_cases h : T.card <;> simp

/-- Deleting `v` from `S` leaves the pairs of `S` avoiding `v`. -/
theorem pairs_erase (G : SimpleGraph V) (S : Finset V) (v : V) :
    pairs G (S.erase v) =
      (((S ×ˢ S).filter (fun p => G.Adj p.1 p.2)).filter (fun p => p.1 ≠ v ∧ p.2 ≠ v)).card := by
  unfold pairs
  congr 1
  ext p
  simp only [mem_filter, mem_product, mem_erase]
  tauto

/-- Double counting: `∑ v ∈ S, pairs G (S.erase v) = (|S| - 2) · pairs G S`. -/
theorem sum_pairs_erase (G : SimpleGraph V) (S : Finset V) :
    ∑ v ∈ S, pairs G (S.erase v) = (S.card - 2) * pairs G S := by
  simp_rw [pairs_erase, card_filter]
  rw [sum_comm, mul_comm, pairs]
  refine sum_const_nat fun p hp => ?_
  rw [mem_filter] at hp
  obtain ⟨hp, hadj⟩ := hp
  · rw [← card_filter]
    have : S.filter (fun v => p.1 ≠ v ∧ p.2 ≠ v) = (S.erase p.1).erase p.2 := by
      ext v
      simp only [mem_filter, mem_erase]
      tauto
    rw [mem_product] at hp
    rw [this, card_erase_of_mem (mem_erase.2 ⟨hadj.ne.symm, hp.2⟩), card_erase_of_mem hp.1]
    omega

/-- A sparse set with at least two elements has a vertex whose deletion keeps it sparse. -/
theorem exists_erase_sparse {G : SimpleGraph V} {ε : ℝ} {S : Finset V} (hS : Sparse G ε S)
    (h2 : 2 ≤ S.card) : ∃ v ∈ S, Sparse G ε (S.erase v) := by
  by_contra hcon
  push_neg at hcon
  have hne : S.Nonempty := card_pos.1 (by omega)
  have hlt : ∑ v ∈ S, ε * (((S.card : ℝ) - 1) * ((S.card : ℝ) - 1 - 1)) <
      ∑ v ∈ S, (pairs G (S.erase v) : ℝ) := by
    refine sum_lt_sum_of_nonempty hne fun v hv => ?_
    have := hcon v hv
    unfold Sparse at this
    rw [card_erase_of_mem hv, Nat.cast_sub (by omega)] at this
    push_cast at this
    linarith
  rw [sum_const, nsmul_eq_mul, ← Nat.cast_sum, sum_pairs_erase, Nat.cast_mul,
    Nat.cast_sub h2] at hlt
  unfold Sparse at hS
  have hn2 : (0 : ℝ) ≤ (S.card : ℝ) - 2 := by
    have : (2 : ℝ) ≤ S.card := by exact_mod_cast h2
    linarith
  have := mul_le_mul_of_nonneg_left hS hn2
  push_cast at hlt
  nlinarith

/-- (B) A sparse set has a sparse subset of every smaller size. -/
theorem exists_subset_card_eq_sparse {G : SimpleGraph V} {ε : ℝ} {S : Finset V}
    (hS : Sparse G ε S) {t : ℕ} (ht : t ≤ S.card) :
    ∃ T ⊆ S, T.card = t ∧ Sparse G ε T := by
  rcases le_or_gt t 1 with h1 | h1
  · obtain ⟨T, hTS, hT⟩ := exists_subset_card_eq ht
    exact ⟨T, hTS, hT, sparse_of_card_le_one (hT ▸ h1)⟩
  obtain ⟨k, hk⟩ : ∃ k, S.card = t + k := ⟨S.card - t, by omega⟩
  induction k generalizing S with
  | zero => exact ⟨S, subset_rfl, by omega, hS⟩
  | succ k ih =>
    obtain ⟨v, hv, hv'⟩ := exists_erase_sparse hS (by omega)
    obtain ⟨T, hT, hTc, hTs⟩ :=
      ih hv' (by rw [card_erase_of_mem hv]; omega) (by rw [card_erase_of_mem hv]; omega)
    exact ⟨T, hT.trans (erase_subset _ _), hTc, hTs⟩

/-! ### Section 2: (A) the bipartite lemma -/

/-- `2 m ε^m ≤ 1` for `m ≥ 1` and `0 ≤ ε ≤ 1/2`. -/
theorem two_mul_pow_mul_le_one {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) {m : ℕ} (hm : 1 ≤ m) :
    2 * ε ^ m * m ≤ 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have h1 : ε ^ (n + 1) ≤ (1 / 2) ^ (n + 1) := pow_le_pow_left₀ hε0 hε _
  have h2 : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
  have h3 : (1 / 2 : ℝ) ^ (n + 1) * 2 ^ n = 1 / 2 := by
    rw [pow_succ, mul_right_comm, ← mul_pow]; norm_num
  calc 2 * ε ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ≤ 2 * (1 / 2) ^ (n + 1) * 2 ^ n := by gcongr
    _ = 1 := by rw [mul_assoc, h3]; norm_num

/-- `n` pairwise disjoint subsets of `S`, each of size `t`, when `n * t ≤ |S|`. -/
theorem exists_disjoint_parts (S : Finset V) (t n : ℕ) (h : n * t ≤ S.card) :
    ∃ W : Fin n → Finset V, (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧ (∀ j, W j ⊆ S) ∧
      ∀ j, (W j).card = t := by
  induction n generalizing S with
  | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    rw [Nat.succ_mul] at h
    obtain ⟨W0, hW0S, hW0⟩ := exists_subset_card_eq (s := S) (n := t) (by omega)
    obtain ⟨W', hd, hsub, hc⟩ := ih (S \ W0) (by rw [card_sdiff_of_subset hW0S, hW0]; omega)
    have h0 : ∀ j, Disjoint W0 (W' j) := fun j =>
      disjoint_left.2 fun x hx hx' => (mem_sdiff.1 (hsub j hx')).2 hx
    refine ⟨Fin.cons W0 W', ?_, ?_, ?_⟩
    · intro i j hij
      induction i using Fin.cases <;> induction j using Fin.cases
      · exact absurd rfl hij
      · simpa using h0 _
      · simpa using (h0 _).symm
      · simp only [Fin.cons_succ]
        exact hd _ _ (fun h => hij (h ▸ rfl))
    · intro j
      induction j using Fin.cases
      · simpa using hW0S
      · simpa using (hsub _).trans sdiff_subset
    · intro j
      induction j using Fin.cases <;> simp [hW0, hc]

/-- Greedy embedding (Fox–Sudakov Lemma 4.1): given pairwise disjoint parts `W j` of size `≥ s`,
either `H'` embeds as an induced subgraph with vertex `j` in `W j`, or there are disjoint
`A, B ⊆ T` with `|A|, |B| ≥ 2 ε^m s / ε` such that every `a ∈ A` has at most `ε|B|`
neighbours in `B` in `G` or every `a ∈ A` has at most `ε|B|` neighbours in `B` in `Gᶜ`. -/
theorem greedy_embed_or_pair (G : SimpleGraph V) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (T : Finset V) (m : ℕ) (H' : SimpleGraph (Fin m)) (W : Fin m → Finset V) (s : ℝ)
    (hs : 0 < s) (hW : ∀ i j, i ≠ j → Disjoint (W i) (W j)) (hWT : ∀ j, W j ⊆ T)
    (hWs : ∀ j, s ≤ (W j).card) :
    (∃ g : Fin m ↪ V, (∀ j, g j ∈ W j) ∧ H' = G.comap g) ∨
    ∃ A B : Finset V, A ⊆ T ∧ B ⊆ T ∧ Disjoint A B ∧
      2 * ε ^ m * s ≤ ε * A.card ∧ 2 * ε ^ m * s ≤ ε * B.card ∧
      ((∀ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) ≤ ε * B.card) ∨
       (∀ a ∈ A, ((B.filter (Gᶜ.Adj a)).card : ℝ) ≤ ε * B.card)) := by
  induction m generalizing s with
  | zero =>
    left
    refine ⟨⟨Fin.elim0, fun a => a.elim0⟩, fun j => j.elim0, ?_⟩
    ext a
    exact a.elim0
  | succ m ih =>
    set N : V → Fin m → Finset V := fun v j => (W j.succ).filter
      (fun w => if H'.Adj 0 j.succ then G.Adj v w else Gᶜ.Adj v w) with hN
    by_cases hgood : ∃ v ∈ W 0, ∀ j, ε * (W j.succ).card ≤ (N v j).card
    · obtain ⟨v, hv, hvj⟩ := hgood
      have hNsub : ∀ j, N v j ⊆ W j.succ := fun j => filter_subset _ _
      rcases ih (H'.comap (Fin.succEmb m)) (fun j => N v j) (ε * s) (mul_pos hε0 hs)
        (fun i j hij => (hW _ _ (fun h => hij (Fin.succ_injective _ h))).mono (hNsub i) (hNsub j))
        (fun j => (hNsub j).trans (hWT _))
        (fun j => (mul_le_mul_of_nonneg_left (hWs _) hε0.le).trans (hvj j)) with
        ⟨g', hg'W, hg'⟩ | ⟨A, B, hA, hB, hAB, hAc, hBc, hdeg⟩
      · left
        have hvg : v ∉ Set.range g' := by
          rintro ⟨j, rfl⟩
          exact disjoint_left.1 (hW 0 j.succ (Fin.succ_ne_zero j).symm) hv (hNsub j (hg'W j))
        have hpat : ∀ j, (if H'.Adj 0 j.succ then G.Adj v (g' j) else Gᶜ.Adj v (g' j)) :=
          fun j => (mem_filter.1 (hg'W j)).2
        refine ⟨⟨Fin.cons v g', Fin.cons_injective_iff.2 ⟨hvg, g'.injective⟩⟩, ?_, ?_⟩
        · intro j
          induction j using Fin.cases
          · simpa using hv
          · simpa using hNsub _ (hg'W _)
        · ext a b
          simp only [comap_adj, Function.Embedding.coeFn_mk]
          induction a using Fin.cases <;> induction b using Fin.cases
          · simp
          · rename_i j
            have := hpat j
            simp only [Fin.cons_zero, Fin.cons_succ]
            split_ifs at this with h
            · simp [h, this]
            · simp only [h, false_iff]
              exact ((compl_adj G _ _).1 this).2
          · rename_i j
            have := hpat j
            simp only [Fin.cons_zero, Fin.cons_succ]
            split_ifs at this with h
            · simp [H'.adj_symm h, G.adj_symm this]
            · rw [H'.adj_comm, G.adj_comm]
              simp only [h, false_iff]
              exact ((compl_adj G _ _).1 this).2
          · rename_i i j
            simp only [Fin.cons_succ]
            have := congrArg (fun K : SimpleGraph (Fin m) => K.Adj i j) hg'
            simpa using this
      · right
        refine ⟨A, B, hA, hB, hAB, ?_, ?_, hdeg⟩
        · rw [pow_succ]; convert hAc using 1; ring
        · rw [pow_succ]; convert hBc using 1; ring
    · push_neg at hgood
      right
      have hW0 : (W 0).Nonempty := card_pos.1 (by exact_mod_cast hs.trans_le (hWs 0))
      have hm : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · obtain ⟨v, hv⟩ := hW0
          obtain ⟨j, -⟩ := hgood v hv
          exact j.elim0
        · exact h
      have hkey := two_mul_pow_mul_le_one hε0.le hε hm
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      let f : V → Fin m := fun v => if h : v ∈ W 0 then (hgood v h).choose else ⟨0, hm⟩
      have hf : ∀ v ∈ W 0, ((N v (f v)).card : ℝ) < ε * (W (f v).succ).card := by
        intro v hv
        simp only [f, dif_pos hv]
        exact (hgood v hv).choose_spec
      obtain ⟨j, -, hj⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := W 0)
        (t := univ) (f := f) (b := s / (m : ℝ)) (fun a _ => mem_univ _) ⟨⟨0, hm⟩, mem_univ _⟩
        (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hm0.ne']
            exact hWs 0)
      have hpow : 0 ≤ ε ^ m := pow_nonneg hε0.le _
      have hsA : 2 * ε ^ m * s ≤ s / m := by
        rw [le_div_iff₀ hm0]
        nlinarith [mul_le_mul_of_nonneg_right hkey hs.le]
      have hsB : 2 * ε ^ m * s ≤ s := by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * ε ^ m)]
      refine ⟨(W 0).filter (fun x => f x = j), W j.succ, (filter_subset _ _).trans (hWT 0),
        hWT _, (hW 0 j.succ (Fin.succ_ne_zero j).symm).mono_left (filter_subset _ _), ?_, ?_, ?_⟩
      · rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left (hsA.trans hj) hε0.le]
      · rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left (hsB.trans (hWs j.succ)) hε0.le]
      · by_cases hadj : H'.Adj 0 j.succ
        · left
          intro a ha
          obtain ⟨ha0, rfl⟩ := mem_filter.1 ha
          refine le_of_lt (lt_of_eq_of_lt ?_ (hf a ha0))
          congr 2
          ext w
          simp [hN, hadj]
        · right
          intro a ha
          obtain ⟨ha0, rfl⟩ := mem_filter.1 ha
          refine le_of_lt (lt_of_eq_of_lt ?_ (hf a ha0))
          congr 2
          ext w
          simp [hN, hadj]

theorem bipartite_lemma (hk : 2 ≤ Fintype.card α) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (H : SimpleGraph α) (G : SimpleGraph V) (S : Finset V) (hS : 2 ≤ S.card)
    (hfree : FreeOn H G S) :
    ∃ A B : Finset V, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      ε ^ (Fintype.card α - 1) * S.card / Fintype.card α ≤ A.card ∧
      ε ^ (Fintype.card α - 1) * S.card / Fintype.card α ≤ B.card ∧
      ((∀ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) ≤ ε * B.card) ∨
       (∀ a ∈ A, ((B.filter (Gᶜ.Adj a)).card : ℝ) ≤ ε * B.card)) := by
  set k := Fintype.card α with hkdef
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hp0 : 0 < ε ^ (k - 1) := pow_pos hε0 _
  have hp1 : ε ^ (k - 1) ≤ 1 := pow_le_one₀ hε0.le (by linarith)
  rcases lt_or_ge S.card k with hSk | hSk
  · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < S.card)
    have hbound : ε ^ (k - 1) * S.card / k ≤ 1 := by
      rw [div_le_one hk0]
      have : (S.card : ℝ) ≤ k := by exact_mod_cast hSk.le
      nlinarith
    refine ⟨{a}, {b}, by simpa using ha, by simpa using hb, disjoint_singleton.2 hab,
      by simpa using hbound, by simpa using hbound, ?_⟩
    by_cases h : G.Adj a b
    · right
      intro x hx
      rw [mem_singleton] at hx
      subst hx
      have : ({b} : Finset V).filter (Gᶜ.Adj x) = ∅ := by
        rw [filter_eq_empty_iff]
        intro y hy
        rw [mem_singleton] at hy
        subst hy
        simp [h]
      rw [this]
      simp
      linarith
    · left
      intro x hx
      rw [mem_singleton] at hx
      subst hx
      have : ({b} : Finset V).filter (G.Adj x) = ∅ := by
        rw [filter_eq_empty_iff]
        intro y hy
        rw [mem_singleton] at hy
        subst hy
        exact h
      rw [this]
      simp
      linarith
  · set t := S.card / k with htdef
    have ht1 : 1 ≤ t := Nat.div_pos hSk (by omega)
    obtain ⟨W, hWd, hWS, hWc⟩ := exists_disjoint_parts S t k (Nat.mul_div_le S.card k)
    let e := Fintype.equivFin α
    rcases greedy_embed_or_pair G hε0 hε S k (H.comap e.symm) W t
        (by exact_mod_cast ht1) hWd hWS (fun j => by rw [hWc]) with
      ⟨g, hgW, hg⟩ | ⟨A, B, hA, hB, hAB, hAc, hBc, hdeg⟩
    · exfalso
      apply hfree
      refine ⟨e.toEmbedding.trans g, fun a => hWS _ (hgW _), ?_⟩
      ext a b
      have := congrArg (fun K : SimpleGraph (Fin k) => K.Adj (e a) (e b)) hg
      simpa using this
    · have hS2 : (S.card : ℝ) ≤ 2 * (k * t) := by
        have h1 := Nat.div_add_mod S.card k
        have h2 := Nat.mod_lt S.card (by omega : 0 < k)
        have h3 : k ≤ k * t := Nat.le_mul_of_pos_right k ht1
        have : S.card ≤ 2 * (k * t) := by rw [← htdef] at h1; omega
        exact_mod_cast this
      have key : ∀ X : Finset V, 2 * ε ^ k * t ≤ ε * X.card →
          ε ^ (k - 1) * S.card / k ≤ X.card := by
        intro X hX
        have hk1 : ε ^ k = ε * ε ^ (k - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [hk1] at hX
        have h2 : 2 * ε ^ (k - 1) * t ≤ X.card :=
          le_of_mul_le_mul_left (by linarith) hε0
        rw [div_le_iff₀ hk0]
        nlinarith [mul_le_mul_of_nonneg_left hS2 hp0.le, mul_le_mul_of_nonneg_left h2 hk0.le]
      exact ⟨A, B, hA, hB, hAB, key A hAc, key B hBc, hdeg⟩

/-! ### Section 3: (C), (D) the density theorem -/

theorem densityProp_mono {ε₁ ε₂ δ δ' : ℝ} (h : DensityProp V α ε₁ ε₂ δ) (hδ : δ' ≤ δ) :
    DensityProp V α ε₁ ε₂ δ' := by
  intro H G S hf
  obtain ⟨T, hT, hc, hs⟩ := h H G S hf
  exact ⟨T, hT, le_trans (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)) hc, hs⟩

theorem densityProp_one {ε₁ ε₂ : ℝ} (h : 1 ≤ ε₁ + ε₂) : DensityProp V α ε₁ ε₂ 1 := by
  intro H G S _
  refine ⟨S, subset_rfl, by simp, ?_⟩
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hG, hGc⟩ := hcon
  unfold Sparse at hG hGc
  push_neg at hG hGc
  have hsum := pairs_add_pairs_compl G S
  have hN : ((S.card * (S.card - 1) : ℕ) : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos S.card with h0 | h0
    · simp [h0]
    · rw [Nat.cast_mul, Nat.cast_sub h0]; simp
  have hN0 : 0 ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) := by
    rw [← hN]; exact Nat.cast_nonneg _
  have hcast : (pairs G S : ℝ) + pairs Gᶜ S = (S.card : ℝ) * ((S.card : ℝ) - 1) := by
    rw [← hN, ← hsum]; push_cast; ring
  nlinarith

/-- `pairs G S` as the sum of the degrees inside `S`. -/
theorem pairs_eq_sum (G : SimpleGraph V) (S : Finset V) :
    pairs G S = ∑ x ∈ S, (S.filter (G.Adj x)).card := by
  simp only [pairs, card_filter, sum_product]

/-- Double counting edges between `A` and `B` from either side. -/
theorem sum_card_filter_adj_comm (G : SimpleGraph V) (A B : Finset V) :
    ∑ b ∈ B, (A.filter (G.Adj b)).card = ∑ a ∈ A, (B.filter (G.Adj a)).card := by
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj (s := B) (t := A)
  simp only [bipartiteAbove, bipartiteBelow] at this
  rw [this]
  refine sum_congr rfl fun a _ => ?_
  simp only [G.adj_comm]

/-- Pairs in a disjoint union: those inside `A`, inside `B`, and twice the cross pairs. -/
theorem pairs_union (G : SimpleGraph V) {A B : Finset V} (h : Disjoint A B) :
    pairs G (A ∪ B) = pairs G A + pairs G B + 2 * ∑ b ∈ B, (A.filter (G.Adj b)).card := by
  have hc : ∀ x, ((A ∪ B).filter (G.Adj x)).card =
      (A.filter (G.Adj x)).card + (B.filter (G.Adj x)).card := by
    intro x
    rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]
  have hs : ∑ a ∈ A, (B.filter (G.Adj a)).card = ∑ b ∈ B, (A.filter (G.Adj b)).card :=
    (sum_card_filter_adj_comm G A B).symm
  rw [pairs_eq_sum, pairs_eq_sum, pairs_eq_sum, sum_union h]
  simp only [hc, sum_add_distrib]
  rw [hs]
  ring

/-- One case of (C) for a graph `G'`: from a density property with `3/2 ε` (or another outcome
`Q`) and a pair `A, B` with every `a ∈ A` having at most `μ|B|` neighbours in `B`, a subset of
size `≥ μ δ L` that is `ε`-sparse in `G'` or satisfies `Q`. -/
theorem step_case (G' : SimpleGraph V) (Q : Finset V → Prop) {S A B : Finset V} {ε μ δ L : ℝ}
    (hε : 0 < ε) (hμ0 : 0 ≤ μ) (hμ : μ ≤ ε / 4) (hμ1 : μ ≤ 1 / 2) (hδ : 0 ≤ δ) (hL : 0 ≤ L)
    (hP : ∀ S' ⊆ S, ∃ T ⊆ S', δ * S'.card ≤ T.card ∧ (Sparse G' (3 / 2 * ε) T ∨ Q T))
    (hA : A ⊆ S) (hB : B ⊆ S) (hAB : Disjoint A B) (hLA : L ≤ A.card) (hLB : L ≤ B.card)
    (hdeg : ∀ a ∈ A, ((B.filter (G'.Adj a)).card : ℝ) ≤ μ * B.card) :
    ∃ T ⊆ S, μ * δ * L ≤ T.card ∧ (Sparse G' ε T ∨ Q T) := by
  have hδL : 0 ≤ δ * L := mul_nonneg hδ hL
  have hμδL : μ * δ * L ≤ δ * L / 2 := by nlinarith
  set x := δ * L / 2 with hx
  set a := ⌈x⌉₊ with ha
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · refine ⟨∅, empty_subset _, ?_, Or.inl (sparse_of_card_le_one (by simp))⟩
    have : x ≤ 0 := Nat.ceil_eq_zero.1 ha0
    simp only [card_empty, CharP.cast_eq_zero]
    linarith
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha0
  have hxa : x ≤ a := Nat.le_ceil x
  obtain ⟨T₁, hT₁A, hT₁c, hT₁⟩ := hP A hA
  have hxT₁ : x ≤ T₁.card := by nlinarith [mul_le_mul_of_nonneg_left hLA hδ]
  rcases hT₁ with hT₁ | hT₁
  swap
  · exact ⟨T₁, hT₁A.trans hA, by linarith, Or.inr hT₁⟩
  obtain ⟨A', hA'T, hA'c, hA'⟩ := exists_subset_card_eq_sparse hT₁ (Nat.ceil_le.2 hxT₁)
  set p : V → Prop := fun b => ((A'.filter (G'.Adj b)).card : ℝ) ≤ ε / 2 * a with hp
  set B₁ := B.filter p with hB₁
  have hsum : ∑ b ∈ B, ((A'.filter (G'.Adj b)).card : ℝ) ≤ a * (μ * B.card) := by
    rw [← Nat.cast_sum, sum_card_filter_adj_comm, Nat.cast_sum]
    calc _ ≤ ∑ u ∈ A', μ * (B.card : ℝ) := sum_le_sum fun u hu => hdeg u (hT₁A (hA'T hu))
      _ = _ := by rw [sum_const, nsmul_eq_mul, hA'c]
  have hB₁c : (B.card : ℝ) / 2 ≤ B₁.card := by
    have hsplit := sum_filter_add_sum_filter_not B p
      (fun b => ((A'.filter (G'.Adj b)).card : ℝ))
    have hnot : ((B.filter (fun b => ¬ p b)).card : ℝ) * (ε / 2 * a) ≤
        ∑ b ∈ B.filter (fun b => ¬ p b), ((A'.filter (G'.Adj b)).card : ℝ) := by
      rw [← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun b hb => ?_
      exact le_of_lt (not_le.1 (mem_filter.1 hb).2)
    have hnn : 0 ≤ ∑ b ∈ B.filter p, ((A'.filter (G'.Adj b)).card : ℝ) :=
      sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hcard := card_filter_add_card_filter_not (s := B) p
    have hpos : 0 < ε / 2 * a := by positivity
    have h1 : ((B.filter (fun b => ¬ p b)).card : ℝ) * (ε / 2 * a) ≤
        (B.card / 2) * (ε / 2 * a) := by
      have : (a : ℝ) * (μ * B.card) ≤ (B.card / 2) * (ε / 2 * a) := by
        have := mul_le_mul_of_nonneg_left hμ (by positivity : (0 : ℝ) ≤ a * B.card)
        nlinarith
      linarith
    have h2 := le_of_mul_le_mul_right h1 hpos
    have h3 : (B₁.card : ℝ) + (B.filter (fun b => ¬ p b)).card = B.card := by
      exact_mod_cast hcard
    linarith
  obtain ⟨T₂, hT₂B, hT₂c, hT₂⟩ := hP B₁ ((filter_subset _ _).trans hB)
  have hxT₂ : x ≤ T₂.card := by
    nlinarith [mul_le_mul_of_nonneg_left hB₁c hδ, mul_le_mul_of_nonneg_left hLB hδ]
  rcases hT₂ with hT₂ | hT₂
  swap
  · exact ⟨T₂, hT₂B.trans ((filter_subset _ _).trans hB), by linarith, Or.inr hT₂⟩
  obtain ⟨B', hB'T, hB'c, hB'⟩ := exists_subset_card_eq_sparse hT₂ (Nat.ceil_le.2 hxT₂)
  have hB'B₁ : B' ⊆ B₁ := hB'T.trans hT₂B
  have hdisj : Disjoint A' B' :=
    hAB.mono (hA'T.trans hT₁A) (hB'B₁.trans (filter_subset _ _))
  refine ⟨A' ∪ B', union_subset (hA'T.trans (hT₁A.trans hA))
    (hB'B₁.trans ((filter_subset _ _).trans hB)), ?_, Or.inl ?_⟩
  · rw [card_union_of_disjoint hdisj, hA'c, hB'c]
    push_cast
    linarith
  · have hcross : (∑ b ∈ B', ((A'.filter (G'.Adj b)).card : ℝ)) ≤ a * (ε / 2 * a) := by
      calc _ ≤ ∑ b ∈ B', ε / 2 * (a : ℝ) :=
            sum_le_sum fun b hb => (mem_filter.1 (hB'B₁ hb)).2
        _ = _ := by rw [sum_const, nsmul_eq_mul, hB'c]
    unfold Sparse at hA' hB' ⊢
    rw [hA'c] at hA'
    rw [hB'c] at hB'
    rw [pairs_union _ hdisj, card_union_of_disjoint hdisj, hA'c, hB'c]
    push_cast
    nlinarith

theorem densityProp_step (hk : 2 ≤ Fintype.card α) {ε₁ ε₂ δ₁ δ₂ : ℝ} (h1 : 0 < ε₁)
    (h2 : 0 < ε₂) (h1' : ε₁ ≤ 1) (h2' : ε₂ ≤ 1) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hP1 : DensityProp V α (3 / 2 * ε₁) ε₂ δ₁) (hP2 : DensityProp V α ε₁ (3 / 2 * ε₂) δ₂) :
    DensityProp V α ε₁ ε₂
      ((min ε₁ ε₂ / 4) ^ Fintype.card α / Fintype.card α * min δ₁ δ₂) := by
  intro H G S hfree
  set k := Fintype.card α with hkdef
  set m := min ε₁ ε₂ with hmdef
  set δ := min δ₁ δ₂ with hδdef
  have hm0 : 0 < m := lt_min h1 h2
  have hm1 : m ≤ ε₁ := min_le_left _ _
  have hm2 : m ≤ ε₂ := min_le_right _ _
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hμ0 : 0 < m / 4 := by positivity
  have hμ : m / 4 ≤ 1 / 4 := by linarith
  have hδ0 : 0 ≤ δ := le_min hδ₁ hδ₂
  have hc0 : 0 ≤ (m / 4) ^ k / k := by positivity
  have hc1 : (m / 4) ^ k / k ≤ 1 := by
    rw [div_le_one hk0]
    exact (pow_le_one₀ hμ0.le (by linarith)).trans hk1
  rcases lt_or_ge S.card 2 with hS | hS
  · have hfree1 : FreeOn H G S := by
      rintro ⟨g, hg, -⟩
      obtain ⟨u, v, huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < k)
      exact huv (g.injective (card_le_one.1 (by omega) _ (hg u) _ (hg v)))
    obtain ⟨T, hTS, hTc, -⟩ := hP1 H G S hfree1
    refine ⟨T, hTS, ?_, Or.inl (sparse_of_card_le_one ((card_le_card hTS).trans (by omega)))⟩
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have : δ ≤ δ₁ := min_le_left _ _
    calc (m / 4) ^ k / k * δ * S.card ≤ 1 * δ * S.card := by gcongr
      _ ≤ δ₁ * S.card := by rw [one_mul]; exact mul_le_mul_of_nonneg_right this hS0
      _ ≤ _ := hTc
  obtain ⟨A, B, hA, hB, hAB, hAc, hBc, hdeg⟩ :=
    bipartite_lemma hk hμ0 (by linarith) H G S hS hfree
  set L := (m / 4) ^ (k - 1) * S.card / k with hL
  have hL0 : 0 ≤ L := by positivity
  have hcL : (m / 4) ^ k / k * S.card = m / 4 * L := by
    rw [hL, show k = (k - 1) + 1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  have key : ∀ δ' : ℝ, δ ≤ δ' → (m / 4) ^ k / k * δ * S.card ≤ m / 4 * δ' * L := by
    intro δ' hδ'
    calc (m / 4) ^ k / k * δ * S.card = δ * (m / 4 * L) := by rw [← hcL]; ring
      _ ≤ δ' * (m / 4 * L) := mul_le_mul_of_nonneg_right hδ' (by positivity)
      _ = _ := by ring
  rcases hdeg with hdeg | hdeg
  · obtain ⟨T, hTS, hTc, hT⟩ := step_case G (Sparse Gᶜ ε₂) h1 hμ0.le (by linarith) (by linarith)
      hδ₁ hL0 (fun S' hS' => hP1 H G S' (hfree.mono hS')) hA hB hAB hAc hBc hdeg
    exact ⟨T, hTS, (key δ₁ (min_le_left _ _)).trans hTc, hT⟩
  · obtain ⟨T, hTS, hTc, hT⟩ := step_case Gᶜ (Sparse G ε₁) h2 hμ0.le (by linarith) (by linarith)
      hδ₂ hL0 (fun S' hS' => by
        obtain ⟨T, hT, hc, hs⟩ := hP2 H G S' (hfree.mono hS')
        exact ⟨T, hT, hc, hs.symm⟩) hA hB hAB hAc hBc (by convert hdeg)
    exact ⟨T, hTS, (key δ₂ (min_le_right _ _)).trans hTc, hT.symm⟩

/-- (D) The density theorem with an explicit number `N` of steps. -/
theorem densityProp_eps (hk : 2 ≤ Fintype.card α) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (N : ℕ) (hN : 1 ≤ (3 / 2 : ℝ) ^ N * ε) :
    DensityProp V α ε ε (((ε / 4) ^ Fintype.card α / Fintype.card α) ^ (2 * N)) := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (ε / 4) ^ Fintype.card α / Fintype.card α := ⟨_, rfl⟩
  obtain ⟨e, hedef⟩ : ∃ e : ℕ → ℝ, e = fun i => (3 / 2 : ℝ) ^ i * ε := ⟨_, rfl⟩
  rw [← hcdef]
  have hk0 : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
  have hk1 : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast (by omega : 1 ≤ Fintype.card α)
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  have hc1 : c ≤ 1 := by
    rw [hcdef, div_le_one hk0]
    exact (pow_le_one₀ (by positivity) (by linarith)).trans hk1
  have he0 : ∀ i, 0 < e i := fun i => by rw [hedef]; positivity
  have hεe : ∀ i, ε ≤ e i := fun i => by
    rw [hedef]; exact le_mul_of_one_le_left hε0.le (one_le_pow₀ (by norm_num))
  have hes : ∀ i, e (i + 1) = 3 / 2 * e i := fun i => by rw [hedef]; simp only [pow_succ]; ring
  have heN : 1 ≤ e N := by rw [hedef]; exact hN
  have key : ∀ r i j, i ≤ N → j ≤ N → (N - i) + (N - j) = r →
      DensityProp V α (e i) (e j) (c ^ r) := by
    intro r
    induction r with
    | zero =>
      intro i j hi hj hr
      have : i = N := by omega
      subst this
      exact densityProp_mono (densityProp_one (by linarith [he0 j])) (pow_le_one₀ hc0 hc1)
    | succ r ih =>
      intro i j hi hj hr
      by_cases h1 : 1 ≤ e i + e j
      · exact densityProp_mono (densityProp_one h1) (pow_le_one₀ hc0 hc1)
      push_neg at h1
      have hiN : i < N := by
        rcases lt_or_eq_of_le hi with h | h
        · exact h
        · subst h; linarith [he0 j]
      have hjN : j < N := by
        rcases lt_or_eq_of_le hj with h | h
        · exact h
        · subst h; linarith [he0 i]
      have hP1 := ih (i + 1) j (by omega) hj (by omega)
      have hP2 := ih i (j + 1) hi (by omega) (by omega)
      rw [hes] at hP1
      rw [hes] at hP2
      have hst := densityProp_step hk (he0 i) (he0 j) (by linarith [he0 j]) (by linarith [he0 i])
        (pow_nonneg hc0 r) (pow_nonneg hc0 r) hP1 hP2
      refine densityProp_mono hst ?_
      rw [min_self, pow_succ']
      gcongr ?_ * _
      rw [hcdef]
      gcongr
      exact le_min (hεe i) (hεe j)
  have h := key (2 * N) 0 0 (Nat.zero_le _) (Nat.zero_le _) (by omega)
  simpa [hedef] using h

/-! ### Section 4: (E) Turán-type bound and (F) the conclusion -/

/-- Greedy independent set: if every vertex of `R` has at most `D` neighbours in `R`, then `R`
has an independent subset `I` with `|R| ≤ (D + 1) |I|`. -/
theorem exists_indep_greedy (G : SimpleGraph V) (D : ℕ) (R : Finset V)
    (hR : ∀ v ∈ R, (R.filter (G.Adj v)).card ≤ D) :
    ∃ I ⊆ R, G.IsIndepSet (I : Set V) ∧ R.card ≤ (D + 1) * I.card := by
  induction R using Finset.strongInduction with
  | H R ih =>
    rcases R.eq_empty_or_nonempty with h | ⟨v, hv⟩
    · exact ⟨∅, empty_subset _, by simp [SimpleGraph.IsIndepSet], by simp [h]⟩
    set N := insert v (R.filter (G.Adj v)) with hN
    set R' := R \ N with hR'
    have hss : R' ⊂ R := by
      refine ssubset_of_subset_of_ne sdiff_subset ?_
      intro heq
      have : v ∈ R' := heq ▸ hv
      rw [hR', Finset.mem_sdiff] at this
      exact this.2 (mem_insert_self _ _)
    obtain ⟨I', hI'R, hI', hI'c⟩ := ih R' hss (fun w hw =>
      (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hR w (sdiff_subset hw)))
    have hvI : v ∉ I' := fun h => by
      have := hI'R h
      rw [hR', Finset.mem_sdiff] at this
      exact this.2 (mem_insert_self _ _)
    refine ⟨insert v I', insert_subset hv (hI'R.trans sdiff_subset), ?_, ?_⟩
    · unfold SimpleGraph.IsIndepSet at hI' ⊢
      rw [coe_insert, Set.pairwise_insert]
      refine ⟨hI', fun b hb _ => ?_⟩
      have hbR := hI'R hb
      rw [hR', Finset.mem_sdiff, hN, mem_insert, mem_filter, not_or, not_and] at hbR
      have hnb : ¬ G.Adj v b := hbR.2.2 hbR.1
      exact ⟨hnb, fun h => hnb h.symm⟩
    · rw [card_insert_of_notMem hvI]
      have h1 : R.card ≤ R'.card + N.card := card_le_card_sdiff_add_card
      have h2 : N.card ≤ D + 1 := (card_insert_le _ _).trans (by have := hR v hv; omega)
      nlinarith

theorem exists_indep_of_sparse {G : SimpleGraph V} {ε : ℝ} (hε : 0 ≤ ε) {T : Finset V}
    (hT : Sparse G ε T) :
    ∃ I ⊆ T, G.IsIndepSet (I : Set V) ∧ (T.card : ℝ) / (2 * (2 * ε * T.card + 1)) ≤ I.card := by
  set X := T.filter (fun v => ¬ ((T.filter (G.Adj v)).card : ℝ) ≤ 2 * ε * T.card) with hX
  set R := T.filter (fun v => ((T.filter (G.Adj v)).card : ℝ) ≤ 2 * ε * T.card) with hR
  have hRX : R.card + X.card = T.card := card_filter_add_card_filter_not _
  have hsum : (pairs G T : ℝ) = ∑ x ∈ T, ((T.filter (G.Adj x)).card : ℝ) := by
    rw [pairs_eq_sum]; push_cast; rfl
  have hXle : ∑ x ∈ X, ((T.filter (G.Adj x)).card : ℝ) ≤
      ∑ x ∈ T, ((T.filter (G.Adj x)).card : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
  have hT0 : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have hXc : 2 * (X.card : ℝ) ≤ T.card := by
    rcases X.eq_empty_or_nonempty with h | h
    · rw [h]; simp
    · have hlt : ∑ x ∈ X, (2 * ε * T.card) < ∑ x ∈ X, ((T.filter (G.Adj x)).card : ℝ) :=
        sum_lt_sum_of_nonempty h (fun x hx => by
          rw [hX, mem_filter] at hx; exact lt_of_not_ge hx.2)
      rw [sum_const, nsmul_eq_mul] at hlt
      unfold Sparse at hT
      have hεT : 0 ≤ ε * T.card := mul_nonneg hε hT0
      by_contra hcon
      push_neg at hcon
      nlinarith
  have hdeg : ∀ v ∈ R, (R.filter (G.Adj v)).card ≤ ⌊2 * ε * T.card⌋₊ := by
    intro v hv
    rw [hR, mem_filter] at hv
    apply Nat.le_floor
    refine le_trans ?_ hv.2
    exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
  obtain ⟨I, hIR, hI, hIc⟩ := exists_indep_greedy G _ R hdeg
  refine ⟨I, hIR.trans (filter_subset _ _), hI, ?_⟩
  have hfl : (⌊2 * ε * T.card⌋₊ : ℝ) ≤ 2 * ε * T.card := Nat.floor_le (by positivity)
  have hIc' : (R.card : ℝ) ≤ ((⌊2 * ε * T.card⌋₊ : ℝ) + 1) * I.card := by exact_mod_cast hIc
  have hRX' : (R.card : ℝ) + X.card = T.card := by exact_mod_cast hRX
  have hI0 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- (E') The Turán-type bound in a simpler form: a sparse set has an independent subset of size
at least `min (|T| / 4) (1 / (8 ε))`. -/
theorem exists_indep_min_of_sparse {G : SimpleGraph V} {ε : ℝ} (hε : 0 < ε) {T : Finset V}
    (hT : Sparse G ε T) :
    ∃ I ⊆ T, G.IsIndepSet (I : Set V) ∧ min ((T.card : ℝ) / 4) (1 / (8 * ε)) ≤ I.card := by
  obtain ⟨I, hIT, hI, hc⟩ := exists_indep_of_sparse hε.le hT
  refine ⟨I, hIT, hI, le_trans ?_ hc⟩
  have ht : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  rcases le_or_gt (2 * ε * T.card) 1 with h | h
  · refine (min_le_left _ _).trans ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  · refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- (F, combinatorial part) A graph on `V` with no induced copy of `H` has an independent set or
a clique of size at least `min (δ |V| / 4) (1 / (8 ε))`, with `δ` from `densityProp_eps`. -/
theorem indepNum_or_cliqueNum_ge (hk : 2 ≤ Fintype.card α) (H : SimpleGraph α)
    (G : SimpleGraph V) (hfree : ¬ ∃ g : α ↪ V, H = G.comap g) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ 1 / 2) (N : ℕ) (hN : 1 ≤ (3 / 2 : ℝ) ^ N * ε) :
    min (((ε / 4) ^ Fintype.card α / Fintype.card α) ^ (2 * N) * Fintype.card V / 4)
        (1 / (8 * ε)) ≤ (G.indepNum : ℝ) ∨
    min (((ε / 4) ^ Fintype.card α / Fintype.card α) ^ (2 * N) * Fintype.card V / 4)
        (1 / (8 * ε)) ≤ (G.cliqueNum : ℝ) := by
  have hF : FreeOn H G univ := fun ⟨g, _, hg⟩ => hfree ⟨g, hg⟩
  obtain ⟨T, -, hTc, hT⟩ := densityProp_eps (V := V) hk hε0 hε N hN H G univ hF
  rw [card_univ] at hTc
  have key : min (((ε / 4) ^ Fintype.card α / Fintype.card α) ^ (2 * N) * Fintype.card V / 4)
      (1 / (8 * ε)) ≤ min ((T.card : ℝ) / 4) (1 / (8 * ε)) :=
    min_le_min (by linarith) le_rfl
  rcases hT with hT | hT
  · left
    obtain ⟨I, -, hI, hIc⟩ := exists_indep_min_of_sparse hε0 hT
    exact key.trans (hIc.trans (by exact_mod_cast hI.card_le_indepNum))
  · right
    obtain ⟨I, -, hI, hIc⟩ := exists_indep_min_of_sparse hε0 hT
    rw [← indepNum_compl]
    exact key.trans (hIc.trans (by exact_mod_cast hI.card_le_indepNum))

/-- (F, analytic part) For `k ≥ 2`, `s ≥ 400 k`, `M = ⌈s / (2k)⌉₊` and `ε = (2/3)^M`:
`exp (s / (10 k)) ≤ min (δ exp (s²) / 4) (1 / (8 ε))` with `δ = ((ε/4)^k / k)^(2M)`. -/
theorem exp_le_min_bound {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 400 * k ≤ s) :
    exp (s / (10 * k)) ≤
      min ((((2 / 3 : ℝ) ^ ⌈s / (2 * k)⌉₊ / 4) ^ k / k) ^ (2 * ⌈s / (2 * k)⌉₊) * exp (s ^ 2) / 4)
        (1 / (8 * (2 / 3 : ℝ) ^ ⌈s / (2 * k)⌉₊)) := by
  set M := ⌈s / (2 * k)⌉₊ with hM
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs0 : 0 ≤ s := by nlinarith
  have hM1 : s / (2 * k) ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < s / (2 * k) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hd : s / (2 * k) * (2 * k) = s := div_mul_cancel₀ _ (by positivity)
  have hM1' : s ≤ 2 * k * M := by nlinarith
  have hM2' : 2 * k * (M : ℝ) ≤ s + 2 * k := by nlinarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  set b := log (3 / 2 : ℝ) with hbdef
  have hb1 : 1 / 3 ≤ b := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    norm_num at this ⊢; linarith
  have hb2 : b ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    linarith
  have h32 : (3 / 2 : ℝ) ^ M = exp (M * b) := by
    rw [Real.exp_nat_mul, hbdef, exp_log (by norm_num)]
  have h23 : (2 / 3 : ℝ) ^ M = exp (-(M * b)) := by
    rw [exp_neg, ← h32, ← inv_pow]; norm_num
  have he1 : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have he2 : 4 ≤ exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]; nlinarith
  have he7 : 8 ≤ exp 7 := by linarith [add_one_le_exp (7 : ℝ)]
  have hek : (k : ℝ) ≤ exp k := by linarith [add_one_le_exp (k : ℝ)]
  refine le_min ?_ ?_
  · -- the `δ n` part
    have hε4 : exp (-(M * b + 2)) ≤ (2 / 3 : ℝ) ^ M / 4 := by
      rw [h23, neg_add, exp_add, le_div_iff₀ (by norm_num), mul_assoc]
      refine mul_le_of_le_one_right (exp_pos _).le ?_
      rw [exp_neg]; rw [inv_mul_le_iff₀ (exp_pos _)]; linarith
    have hbase : exp (-(k * (M * b + 3))) ≤ ((2 / 3 : ℝ) ^ M / 4) ^ k / k := by
      have : exp (-(k * (M * b + 3))) = exp (-(M * b + 2)) ^ k * exp (-k) := by
        rw [← Real.exp_nat_mul, ← exp_add]; ring_nf
      rw [this, le_div_iff₀ (by positivity), mul_assoc]
      have hk1 : exp (-k) * k ≤ 1 := by rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]; linarith
      calc exp (-(M * b + 2)) ^ k * (exp (-k) * k) ≤ exp (-(M * b + 2)) ^ k * 1 :=
            mul_le_mul_of_nonneg_left hk1 (by positivity)
        _ ≤ _ := by rw [mul_one]; exact pow_le_pow_left₀ (exp_pos _).le hε4 k
    have hδ : exp (-(2 * M * (k * (M * b + 3)))) ≤
        (((2 / 3 : ℝ) ^ M / 4) ^ k / k) ^ (2 * M) := by
      have : exp (-(2 * M * (k * (M * b + 3)))) = exp (-(k * (M * b + 3))) ^ (2 * M) := by
        rw [← Real.exp_nat_mul]; push_cast; ring_nf
      rw [this]
      exact pow_le_pow_left₀ (exp_pos _).le hbase _
    have hpoly : s / (10 * k) + 2 + 2 * M * (k * (M * b + 3)) ≤ s ^ 2 := by
      have h1 : s / (10 * k) ≤ s := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      have h2 : M * b ≤ M / 2 := by nlinarith
      have h3 : 2 * M * (k * (M * b + 3)) ≤ k * M * (M + 6) := by
        have : 0 ≤ k * (M : ℝ) := by positivity
        nlinarith
      have h4 : 4 * (M : ℝ) ≤ s + 2 * k := by nlinarith
      have h5 : k * (M : ℝ) * (M + 6) ≤ (s / 2 + k) * ((s + 2 * k) / 4 + 6) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have hks : (k : ℝ) ≤ s / 400 := by linarith
      nlinarith
    calc exp (s / (10 * k)) ≤ exp (-(2 * M * (k * (M * b + 3)))) * exp (s ^ 2) * exp (-2) := by
          rw [← exp_add, ← exp_add, exp_le_exp]; linarith
      _ ≤ (((2 / 3 : ℝ) ^ M / 4) ^ k / k) ^ (2 * M) * exp (s ^ 2) * (1 / 4) := by
          gcongr
          rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; norm_num; exact he2
      _ = _ := by ring
  · -- the `1 / ε` part
    rw [h23, le_div_iff₀ (by positivity)]
    calc exp (s / (10 * k)) * (8 * exp (-(M * b))) ≤ exp (s / (10 * k)) * (exp 7 * exp (-(M * b))) := by
          gcongr
      _ = exp (s / (10 * k) + 7 - M * b) := by rw [← exp_add, ← exp_add]; ring_nf
      _ ≤ exp 0 := by
          rw [exp_le_exp]
          have h1 : s / (10 * k) ≤ s / (20 * k) + s / (20 * k) := by ring_nf; rfl
          have h2 : s / (20 * k) ≤ M / 10 := by
            rw [div_le_iff₀ (by positivity)]; nlinarith
          have h3 : (20 : ℝ) ≤ s / (20 * k) := by
            rw [le_div_iff₀ (by positivity)]; nlinarith
          nlinarith
      _ = 1 := exp_zero
end Erdos61P5
