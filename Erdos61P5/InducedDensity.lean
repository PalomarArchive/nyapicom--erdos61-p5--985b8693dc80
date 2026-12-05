module

public import Erdos61P5.InducedFree
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Induced subgraph density (Bucić–Nguyen–Scott–Seymour)

Lemmas from M. Bucić, T. Nguyen, A. Scott, P. Seymour, *Induced subgraph density. I. A loglog
step towards Erdős–Hajnal*, arXiv:2301.10147v3: counting induced copies (`ind`), sparse pairs and
blowups (4.1, 4.2), Theorem 2.4, Lemma 4.3, Theorem 4.4 (restricted blockades), Lemma 5.1
(divisive blockades) and the density increment of Theorem 5.2 specialised to `ℓ(x) = log(1/x)`
(`exists_sparse_of_freeOn_loglog`).

Written with Claude (Anthropic) in the Aquifer project (2026-12).
-/

open SimpleGraph Finset Real Filter
open scoped Classical

@[expose] public section

namespace Erdos61P5

universe u

/-! ### Definitions -/

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V] {α : Type u} [Fintype α] [DecidableEq α]

/-- Induced copies of `H` in `G` inside `S` (counted as embeddings). -/
noncomputable def ind (H : SimpleGraph α) (G : SimpleGraph V) (S : Finset V) : ℕ :=
  (univ.filter fun f : α ↪ V => (∀ a, f a ∈ S) ∧ H = G.comap f).card

/-- Every vertex of `A` has at most `x |B|` neighbours in `B` (paper: `A` is `x`-sparse to `B`). -/
def SparseTo (G : SimpleGraph V) (x : ℝ) (A B : Finset V) : Prop :=
  ∀ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) ≤ x * B.card

/-- Ordered pairs `(a, b) ∈ A × B` with `a ~ b`. -/
noncomputable def cross (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ((A ×ˢ B).filter fun p => G.Adj p.1 p.2).card

/-- `H` with the vertex `g` deleted. -/
abbrev del (H : SimpleGraph α) (g : α) : SimpleGraph {a // a ≠ g} :=
  H.comap (Function.Embedding.subtype _)

/-- A `(t, q)`-blowup of `H[I]` in `S`: disjoint parts `A i` (`i ∈ I`) of size `t`; parts of
non-adjacent vertices are `q`-sparse in `G`, parts of adjacent vertices `q`-sparse in `Gᶜ`. -/
def IsBlowup (H : SimpleGraph α) (G : SimpleGraph V) (I : Finset α) (t : ℕ) (q : ℝ)
    (A : α → Finset V) (S : Finset V) : Prop :=
  (∀ i ∈ I, A i ⊆ S ∧ (A i).card = t) ∧
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j) ∧
    (H.Adj i j → SparseTo Gᶜ q (A i) (A j)) ∧ (¬ H.Adj i j → SparseTo G q (A i) (A j))

/-- A blockade of length `L` and width `w` in `S`: disjoint blocks, later blocks `x`-sparse to
earlier ones. -/
def IsBlockade (G : SimpleGraph V) (x : ℝ) (L w : ℕ) (B : ℕ → Finset V) (S : Finset V) : Prop :=
  (∀ i < L, B i ⊆ S ∧ w ≤ (B i).card) ∧
  ∀ i j, i < j → j < L → Disjoint (B i) (B j) ∧ SparseTo G x (B j) (B i)

/-- An `x`-restricted blockade: for each `i`, the later blocks are `x`-sparse to `B i` in `G` or
all of them in `Gᶜ`. -/
def IsRestrictedBlockade (G : SimpleGraph V) (x : ℝ) (L w : ℕ) (B : ℕ → Finset V)
    (S : Finset V) : Prop :=
  (∀ i < L, B i ⊆ S ∧ w ≤ (B i).card) ∧
  (∀ i j, i < j → j < L → Disjoint (B i) (B j)) ∧
  ∀ i < L, (∀ j, i < j → j < L → SparseTo G x (B j) (B i)) ∨
    (∀ j, i < j → j < L → SparseTo Gᶜ x (B j) (B i))

/-- Every `H`-free `F` with `|F| ≥ m` has a subset of relative size `β` that is sparse in `G`
(density `ε₁`) or in `Gᶜ` (density `ε₂`). -/
def DP (H : SimpleGraph α) (G : SimpleGraph V) (m ε₁ ε₂ β : ℝ) : Prop :=
  ∀ F : Finset V, m ≤ F.card → FreeOn H G F →
    ∃ T ⊆ F, β * F.card ≤ T.card ∧ (Sparse G ε₁ T ∨ Sparse Gᶜ ε₂ T)

end Defs

/-- `H`-free sets have blockades of length `log (1/x)` and width `⌊x^d |S|⌋` (paper 5.1). -/
def Divisive {α : Type u} [Fintype α] [DecidableEq α] (H : SimpleGraph α) (d : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (S : Finset W) (x : ℝ),
    0 < x → x ≤ 1 / (8 * Fintype.card α) → S.Nonempty → FreeOn H G S →
    ∃ L : ℕ, Real.log (1 / x) ≤ L ∧ ∃ B : ℕ → Finset W,
      IsBlockade G x L ⌊x ^ d * S.card⌋₊ B S ∨ IsBlockade Gᶜ x L ⌊x ^ d * S.card⌋₊ B S

/-! ### Section 1: basics (4.1, 4.2) -/

section Basics

variable {V : Type*} [Fintype V] [DecidableEq V] {α : Type u} [Fintype α] [DecidableEq α]

theorem ind_mono (H : SimpleGraph α) (G : SimpleGraph V) {S T : Finset V} (h : S ⊆ T) :
    ind H G S ≤ ind H G T := by
  unfold ind
  refine card_le_card fun f hf => ?_
  simp only [mem_filter, mem_univ, true_and] at hf ⊢
  exact ⟨fun a => h (hf.1 a), hf.2⟩

theorem freeOn_iff_ind_eq_zero (H : SimpleGraph α) (G : SimpleGraph V) (S : Finset V) :
    FreeOn H G S ↔ ind H G S = 0 := by
  simp [FreeOn, ind, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- `cross G A B` as the sum over `a ∈ A` of the number of neighbours of `a` in `B`. -/
theorem cross_eq_sum (G : SimpleGraph V) (A B : Finset V) :
    cross G A B = ∑ a ∈ A, (B.filter (G.Adj a)).card := by
  unfold cross
  rw [Finset.card_filter, Finset.sum_product]
  exact sum_congr rfl fun a _ => (Finset.card_filter _ _).symm

theorem cross_le_of_sparseTo {G : SimpleGraph V} {x : ℝ} {A B : Finset V}
    (h : SparseTo G x A B) : (cross G A B : ℝ) ≤ x * A.card * B.card := by
  rw [cross_eq_sum, Nat.cast_sum]
  calc ∑ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) ≤ ∑ _a ∈ A, x * B.card := sum_le_sum h
    _ = x * A.card * B.card := by rw [sum_const, nsmul_eq_mul]; ring

theorem cross_comm (G : SimpleGraph V) (A B : Finset V) : cross G A B = cross G B A := by
  unfold cross
  refine card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p hp
    simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p _; rfl
  · intro p _; rfl

/-- Markov on degrees (BNSS 4.1): if the edges between `A` and `B` are at most `c |A||B|`, then at
least half of `A` has at most `2c |B|` neighbours in `B` each. Use it to pass from an edge count
between two sets to a one-sided sparse pair (`SparseTo`). -/
theorem exists_half_sparseTo (G : SimpleGraph V) {c : ℝ} (hc : 0 ≤ c) (A B : Finset V)
    (h : (cross G A B : ℝ) ≤ c * A.card * B.card) :
    ∃ A' ⊆ A, (A.card : ℝ) ≤ 2 * A'.card ∧ SparseTo G (2 * c) A' B := by
  set P : V → Prop := fun a => ((B.filter (G.Adj a)).card : ℝ) ≤ 2 * c * B.card
  refine ⟨A.filter P, filter_subset _ _, ?_, fun a ha => (mem_filter.mp ha).2⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) P
  have hA : (A.card : ℝ) = (A.filter P).card + (A.filter fun a => ¬ P a).card := by
    exact_mod_cast hsplit.symm
  rcases (A.filter fun a => ¬ P a).eq_empty_or_nonempty with he | hne
  · rw [he, card_empty, Nat.cast_zero] at hA
    have : (0 : ℝ) ≤ (A.filter P).card := Nat.cast_nonneg _
    linarith
  have hcross : (cross G A B : ℝ) = ∑ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) := by
    rw [cross_eq_sum, Nat.cast_sum]
  have h2 : ∑ a ∈ A.filter (fun a => ¬ P a), ((B.filter (G.Adj a)).card : ℝ) ≤
      ∑ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
  have h3 : ∑ _a ∈ A.filter (fun a => ¬ P a), (2 * c * B.card) <
      ∑ a ∈ A.filter (fun a => ¬ P a), ((B.filter (G.Adj a)).card : ℝ) :=
    sum_lt_sum_of_nonempty hne (fun a ha => lt_of_not_ge (mem_filter.mp ha).2)
  rw [sum_const, nsmul_eq_mul] at h3
  set m : ℝ := ((A.filter fun a => ¬ P a).card : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hB : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hX : 0 < c * B.card := by
    rcases (mul_nonneg hc hB).lt_or_eq with hX | hX
    · exact hX
    · have e : c * A.card * B.card = A.card * (c * B.card) := by ring
      rw [e, ← hX, mul_zero] at h
      have e2 : m * (2 * c * B.card) = 2 * m * (c * B.card) := by ring
      rw [e2, ← hX, mul_zero] at h3
      linarith
  have key : m * 2 * (c * B.card) < A.card * (c * B.card) := by nlinarith
  have := lt_of_mul_lt_mul_right key hX.le
  linarith

/-- In a `(t, 1/k)`-blowup, a partial choice `g` on `I` (`|I| < k`, `j ∉ I`) has at least `t/k`
extensions into `A j` with the right adjacencies to every chosen vertex. -/
theorem card_ext_ge {H : SimpleGraph α} {G : SimpleGraph V} {t : ℕ} {A : α → Finset V}
    {S : Finset V} (hA : IsBlowup H G univ t (1 / Fintype.card α) A S) {I : Finset α} {j : α}
    (hj : j ∉ I) (g : (a : α) → a ∈ I → V) (hg : ∀ i (hi : i ∈ I), g i hi ∈ A i)
    (hk : I.card + 1 ≤ Fintype.card α) :
    (t : ℝ) / Fintype.card α ≤
      ((A j).filter fun v => ∀ i (hi : i ∈ I), (G.Adj (g i hi) v ↔ H.Adj i j)).card := by
  set k := Fintype.card α
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hcard : (A j).card = t := (hA.1 j (mem_univ _)).2
  have hsub : (A j).filter (fun v => ¬ ∀ i (hi : i ∈ I), (G.Adj (g i hi) v ↔ H.Adj i j)) ⊆
      I.attach.biUnion fun i => (A j).filter fun v => ¬ (G.Adj (g i.1 i.2) v ↔ H.Adj i.1 j) := by
    intro v hv
    simp only [mem_filter, not_forall] at hv
    obtain ⟨hvA, i, hi, hne⟩ := hv
    exact mem_biUnion.mpr ⟨⟨i, hi⟩, mem_attach _ _, mem_filter.mpr ⟨hvA, hne⟩⟩
  have hbad : ∀ i ∈ I.attach,
      (((A j).filter fun v => ¬ (G.Adj (g i.1 i.2) v ↔ H.Adj i.1 j)).card : ℝ) ≤ 1 / k * t := by
    rintro ⟨i, hi⟩ -
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    obtain ⟨hdisj, hadj, hnadj⟩ := hA.2 i (mem_univ _) j (mem_univ _) hij
    have hne : ∀ v ∈ A j, g i hi ≠ v := fun v hv h =>
      Finset.disjoint_left.mp hdisj (hg i hi) (h ▸ hv)
    by_cases hH : H.Adj i j
    · have := hadj hH (g i hi) (hg i hi)
      rw [hcard] at this
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) this
      intro v hv
      simp only [mem_filter, hH, iff_true] at hv ⊢
      exact ⟨hv.1, (compl_adj G _ _).mpr ⟨hne v hv.1, hv.2⟩⟩
    · have := hnadj hH (g i hi) (hg i hi)
      rw [hcard] at this
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) this
      intro v hv
      simp only [mem_filter, hH, iff_false, not_not] at hv ⊢
      exact hv
  have hsplit := Finset.card_filter_add_card_filter_not (s := A j)
    (fun v => ∀ i (hi : i ∈ I), (G.Adj (g i hi) v ↔ H.Adj i j))
  have hbadsum : (((A j).filter (fun v => ¬ ∀ i (hi : i ∈ I),
      (G.Adj (g i hi) v ↔ H.Adj i j))).card : ℝ) ≤ I.card * (1 / k * t) := by
    calc _ ≤ ((I.attach.biUnion fun i => (A j).filter fun v =>
          ¬ (G.Adj (g i.1 i.2) v ↔ H.Adj i.1 j)).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
      _ ≤ ∑ i ∈ I.attach, (((A j).filter fun v =>
          ¬ (G.Adj (g i.1 i.2) v ↔ H.Adj i.1 j)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
      _ ≤ ∑ _i ∈ I.attach, 1 / k * (t : ℝ) := sum_le_sum hbad
      _ = I.card * (1 / k * t) := by rw [sum_const, card_attach, nsmul_eq_mul]
  have ht := congrArg (Nat.cast (R := ℝ)) hsplit
  push_cast at ht
  rw [hcard] at ht
  have hIk : (I.card : ℝ) ≤ (k : ℝ) - 1 := by
    have : ((I.card + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    push_cast at this; linarith
  have h1 : (I.card : ℝ) * (1 / k * t) ≤ ((k : ℝ) - 1) * (1 / k * t) :=
    mul_le_mul_of_nonneg_right hIk (by positivity)
  have h2 : ((k : ℝ) - 1) * (1 / k * t) = t - t / k := by field_simp
  linarith

/-- Partial choices on `I` with the right adjacencies: at least `(t/k)^|I|` of them. -/
theorem card_good_ge {H : SimpleGraph α} {G : SimpleGraph V} {t : ℕ} {A : α → Finset V}
    {S : Finset V} (hA : IsBlowup H G univ t (1 / Fintype.card α) A S) (I : Finset α)
    (hI : I.card ≤ Fintype.card α) :
    ((t : ℝ) / Fintype.card α) ^ I.card ≤ ((I.pi A).filter fun f =>
      ∀ a (ha : a ∈ I) b (hb : b ∈ I), a ≠ b → (G.Adj (f a ha) (f b hb) ↔ H.Adj a b)).card := by
  induction I using Finset.induction_on with
  | empty => simp [Finset.pi_empty]
  | insert j I hj ih =>
    rw [card_insert_of_notMem hj] at hI ⊢
    set GoodI := (I.pi A).filter fun f =>
      ∀ a (ha : a ∈ I) b (hb : b ∈ I), a ≠ b → (G.Adj (f a ha) (f b hb) ↔ H.Adj a b)
    set Ext : ((a : α) → a ∈ I → V) → Finset V := fun g =>
      (A j).filter fun v => ∀ i (hi : i ∈ I), (G.Adj (g i hi) v ↔ H.Adj i j)
    set F : (Σ _ : ((a : α) → a ∈ I → V), V) → ((a : α) → a ∈ insert j I → V) :=
      fun p => Pi.cons I j p.2 p.1
    have hne : ∀ a ∈ I, j ≠ a := fun a ha h => hj (h ▸ ha)
    have hsub : (GoodI.sigma Ext).image F ⊆ ((insert j I).pi A).filter fun f =>
        ∀ a (ha : a ∈ insert j I) b (hb : b ∈ insert j I), a ≠ b →
          (G.Adj (f a ha) (f b hb) ↔ H.Adj a b) := by
      intro f hf
      obtain ⟨⟨g, v⟩, hp, rfl⟩ := mem_image.mp hf
      simp only [mem_sigma, GoodI, Ext, mem_filter, Finset.mem_pi] at hp
      obtain ⟨⟨hgA, hgood⟩, hvA, hv⟩ := hp
      simp only [mem_filter, Finset.mem_pi, F]
      constructor
      · intro a ha
        by_cases haj : a = j
        · subst haj; rw [Pi.cons_same]; exact hvA
        · rw [Pi.cons_ne (Ne.symm haj)]; exact hgA _ _
      · intro a ha b hb hab
        by_cases haj : a = j
        · subst haj
          have hbI : b ∈ I := (mem_insert.mp hb).resolve_left (Ne.symm hab)
          rw [Pi.cons_same, Pi.cons_ne hab, G.adj_comm, H.adj_comm]
          exact hv b hbI
        · have haI : a ∈ I := (mem_insert.mp ha).resolve_left haj
          rw [Pi.cons_ne (Ne.symm haj)]
          by_cases hbj : b = j
          · subst hbj; rw [Pi.cons_same]; exact hv a haI
          · have hbI : b ∈ I := (mem_insert.mp hb).resolve_left hbj
            rw [Pi.cons_ne (Ne.symm hbj)]
            exact hgood a haI b hbI hab
    have hinj : Set.InjOn F (GoodI.sigma Ext : Set _) := by
      rintro ⟨g, v⟩ - ⟨g', v'⟩ - h
      have hv : v = v' := by
        have := congr_fun (congr_fun h j) (mem_insert_self j I)
        simpa [F, Pi.cons_same] using this
      subst hv
      have hg : g = g' := Pi.cons_injective hj h
      subst hg; rfl
    have hgk : ∀ g ∈ GoodI, (t : ℝ) / Fintype.card α ≤ (Ext g).card := by
      intro g hg
      simp only [GoodI, mem_filter, Finset.mem_pi] at hg
      exact card_ext_ge hA hj g hg.1 hI
    calc ((t : ℝ) / Fintype.card α) ^ (I.card + 1)
        = ((t : ℝ) / Fintype.card α) ^ I.card * ((t : ℝ) / Fintype.card α) := pow_succ _ _
      _ ≤ GoodI.card * ((t : ℝ) / Fintype.card α) :=
        mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)
      _ = ∑ _g ∈ GoodI, ((t : ℝ) / Fintype.card α) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ g ∈ GoodI, ((Ext g).card : ℝ) := sum_le_sum hgk
      _ = ((GoodI.sigma Ext).card : ℝ) := by rw [card_sigma]; push_cast; rfl
      _ = (((GoodI.sigma Ext).image F).card : ℝ) := by rw [card_image_of_injOn hinj]
      _ ≤ _ := by exact_mod_cast card_le_card hsub

/-- A full choice with the right adjacencies is an induced copy: `ind` is at least their number. -/
theorem card_good_le_ind {H : SimpleGraph α} {G : SimpleGraph V} {t : ℕ} {A : α → Finset V}
    {S : Finset V} {q : ℝ} (hA : IsBlowup H G univ t q A S) :
    ((univ.pi A).filter fun f => ∀ i (hi : i ∈ (univ : Finset α)) j (hj : j ∈ (univ : Finset α)),
      i ≠ j → (G.Adj (f i hi) (f j hj) ↔ H.Adj i j)).card ≤ ind H G S := by
  set Good := (univ.pi A).filter fun f => ∀ i (hi : i ∈ (univ : Finset α)) j
    (hj : j ∈ (univ : Finset α)), i ≠ j → (G.Adj (f i hi) (f j hj) ↔ H.Adj i j)
  have hinj : ∀ f ∈ Good, Function.Injective (fun a => f a (mem_univ a)) := by
    intro f hf a b hab
    by_contra hne
    simp only [Good, mem_filter, Finset.mem_pi] at hf
    have hab' : f a (mem_univ a) = f b (mem_univ b) := hab
    have h1 := hf.1
    exact Finset.disjoint_left.mp (hA.2 a (mem_univ _) b (mem_univ _) hne).1
      (h1 a (mem_univ a)) (hab' ▸ h1 b (mem_univ b))
  rcases Good.eq_empty_or_nonempty with he | ⟨f0, hf0⟩
  · rw [he, card_empty]; exact Nat.zero_le _
  let E : ((a : α) → a ∈ (univ : Finset α) → V) → (α ↪ V) := fun f =>
    if h : Function.Injective (fun a => f a (mem_univ a)) then ⟨_, h⟩ else ⟨_, hinj f0 hf0⟩
  unfold ind
  refine card_le_card_of_injOn E ?_ ?_
  · intro f hf
    have hf' := hf
    simp only [Good, coe_filter, Finset.mem_pi, Set.mem_setOf_eq] at hf'
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, E, dif_pos (hinj f hf)]
    refine ⟨fun a => (hA.1 a (mem_univ a)).1 (hf'.1 a (mem_univ a)), ?_⟩
    ext a b
    simp only [comap_adj, Function.Embedding.coeFn_mk]
    by_cases hab : a = b
    · subst hab; simp
    · exact (hf'.2 a (mem_univ a) b (mem_univ b) hab).symm
  · intro f hf f' hf' h
    simp only [E, dif_pos (hinj f hf), dif_pos (hinj f' hf')] at h
    funext a ha
    exact congr_fun (congr_arg DFunLike.coe h) a

/-- Many induced copies from a blowup (BNSS 4.2): disjoint parts of size `t`, one per vertex of
`H`, pairwise `1/k`-sparse in `G` (non-edges of `H`) or `Gᶜ` (edges), give at least `(t/k)^k`
induced copies of `H`. Use it to count copies of `H` when a blowup-like structure is found. -/
theorem ind_ge_of_blowup (H : SimpleGraph α) (G : SimpleGraph V) (t : ℕ) (A : α → Finset V)
    (S : Finset V) (hA : IsBlowup H G univ t (1 / Fintype.card α) A S) :
    ((t : ℝ) / Fintype.card α) ^ Fintype.card α ≤ ind H G S := by
  have h := card_good_ge hA univ (by rw [card_univ])
  rw [card_univ] at h
  exact h.trans (by exact_mod_cast card_good_le_ind hA)

theorem IsBlockade.take {G : SimpleGraph V} {x : ℝ} {L L' w : ℕ} {B : ℕ → Finset V}
    {S : Finset V} (h : IsBlockade G x L w B S) (hL : L' ≤ L) : IsBlockade G x L' w B S :=
  ⟨fun i hi => h.1 i (by omega), fun i j hij hj => h.2 i j hij (by omega)⟩

end Basics

/-! ### Section 2: (2.4) the counting lemma -/

section Counting

variable {V : Type*} [Fintype V] [DecidableEq V] {α : Type u} [Fintype α] [DecidableEq α]

/-- `H` with the edges `g j`, `j ∉ T`, removed (paper: `H_t` for `T = {h_1, …, h_t}`). -/
def HT (H : SimpleGraph α) (g : α) (T : Finset α) : SimpleGraph α where
  Adj a b := H.Adj a b ∧ (a = g → b ∈ T) ∧ (b = g → a ∈ T)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => H.loopless.irrefl a h.1⟩

theorem HT_adj_of_ne {H : SimpleGraph α} {g : α} {T : Finset α} {a b : α} (ha : a ≠ g)
    (hb : b ≠ g) : (HT H g T).Adj a b ↔ H.Adj a b := by
  simp [HT, ha, hb]

theorem HT_adj_left {H : SimpleGraph α} {g : α} {T : Finset α} {b : α} :
    (HT H g T).Adj g b ↔ H.Adj g b ∧ b ∈ T := by
  simp only [HT]
  constructor
  · rintro ⟨h1, h2, -⟩; exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun _ => h2, fun hb => ?_⟩
    subst hb; exact absurd h1 (H.irrefl)

theorem HT_neighborFinset (H : SimpleGraph α) (g : α) : HT H g (H.neighborFinset g) = H := by
  ext a b
  simp only [HT, mem_neighborFinset]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, fun ha => ?_, fun hb => ?_⟩
    · subst ha; exact h
    · subst hb; exact h.symm

/-- Copies of `HT H g T` with `g ↦ A` and the other vertices `↦ B`, as injective maps
(paper: `τ_t`). -/
noncomputable def tau (H : SimpleGraph α) (g : α) (G : SimpleGraph V) (A B : Finset V)
    (T : Finset α) : ℕ :=
  (univ.filter fun f : α → V => Function.Injective f ∧ f g ∈ A ∧ (∀ a, a ≠ g → f a ∈ B) ∧
    ∀ i j, (G.Adj (f i) (f j) ↔ (HT H g T).Adj i j)).card

/-- `τ` for all neighbours of `g` counts some induced copies of `H` in `A ∪ B`. -/
theorem tau_le_ind (H : SimpleGraph α) (g : α) (G : SimpleGraph V) (A B : Finset V) :
    tau H g G A B (H.neighborFinset g) ≤ ind H G (A ∪ B) := by
  unfold tau ind
  rw [HT_neighborFinset]
  calc _ ≤ (Finset.image (fun e : α ↪ V => (⇑e : α → V))
        (univ.filter fun f : α ↪ V => (∀ a, f a ∈ A ∪ B) ∧ H = G.comap f)).card := by
        refine card_le_card fun f hf => ?_
        simp only [mem_filter, mem_univ, true_and] at hf
        obtain ⟨hinj, hg, hB, hadj⟩ := hf
        refine mem_image.mpr ⟨Function.Embedding.mk f hinj, ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun a => ?_, ?_⟩
        · by_cases ha : a = g
          · subst ha; exact mem_union_left _ hg
          · exact mem_union_right _ (hB a ha)
        · ext i j
          simp [hadj]
    _ ≤ _ := card_image_le

/-- `e` on `α ∖ {g}` extended by `g ↦ a`. -/
def glue1 (g : α) (a : V) (e : {i // i ≠ g} → V) : α → V := fun i =>
  if hi : i = g then a else e ⟨i, hi⟩

theorem glue1_g {g : α} (a : V) (e : {i // i ≠ g} → V) : glue1 g a e g = a := dif_pos rfl

theorem glue1_j {g : α} (a : V) (e : {i // i ≠ g} → V) (j : {i // i ≠ g}) :
    glue1 g a e j = e j := dif_neg j.2

theorem ne_cases (g i : α) : g = i ∨ ∃ j : {a // a ≠ g}, (j : α) = i := by
  by_cases hi : i = g
  · exact Or.inl hi.symm
  · exact Or.inr ⟨⟨i, hi⟩, rfl⟩

/-- Not (i) of 2.4: each `a ∈ A` with a copy of `H - g` among its non-neighbours in `B` gives a
copy of `H` with `g` isolated, so `τ_∅ ≥ x^b (x|B|)^(k-1) |A|`. -/
theorem tau_empty_ge (H : SimpleGraph α) (g : α) (G : SimpleGraph V) (b : ℕ) {x : ℝ}
    (hx0 : 0 ≤ x) (A B : Finset V) (hAB : Disjoint A B)
    (hnon : ∀ a ∈ A, x * B.card ≤ ((B.filter fun v => ¬ G.Adj a v).card : ℝ))
    (hi : ∀ B' ⊆ B, x * B.card ≤ B'.card →
      x ^ b * (B'.card : ℝ) ^ (Fintype.card α - 1) ≤ ind (del H g) G B') :
    x ^ b * (x * B.card) ^ (Fintype.card α - 1) * A.card ≤ tau H g G A B ∅ := by
  set k := Fintype.card α
  set Ba : V → Finset V := fun a => B.filter fun v => ¬ G.Adj a v with hBa
  set I : V → Finset ({a // a ≠ g} ↪ V) := fun a =>
    univ.filter fun e => (∀ i, e i ∈ Ba a) ∧ del H g = G.comap e with hI
  have hIc : ∀ a, (I a).card = ind (del H g) G (Ba a) := fun a => rfl
  have hcard : (A.sigma I).card ≤ tau H g G A B ∅ := by
    unfold tau
    refine card_le_card_of_injOn (fun p : Σ _ : V, {a // a ≠ g} ↪ V => glue1 g p.1 p.2) ?_ ?_
    · rintro ⟨a, e⟩ hp
      simp only [mem_coe, mem_sigma, hI, hBa, mem_filter, mem_univ, true_and] at hp
      obtain ⟨haA, heB, hdel⟩ := hp
      have hne : ∀ i, e i ≠ a := fun i he =>
        Finset.disjoint_left.mp hAB haA (by rw [← he]; exact (heB i).1)
      simp only [mem_coe, mem_filter, mem_univ, true_and]
      refine ⟨fun i j hij => ?_, by rw [glue1_g]; exact haA, fun i hi => ?_, fun i j => ?_⟩
      · rcases ne_cases g i with rfl | ⟨i, rfl⟩ <;> rcases ne_cases g j with rfl | ⟨j, rfl⟩ <;>
          simp only [glue1_g, glue1_j] at hij
        · rfl
        · exact absurd hij.symm (hne j)
        · exact absurd hij (hne i)
        · exact congrArg Subtype.val (e.injective hij)
      · rcases ne_cases g i with rfl | ⟨i, rfl⟩
        · exact absurd rfl hi
        · rw [glue1_j]; exact (heB i).1
      · rcases ne_cases g i with rfl | ⟨i, rfl⟩ <;> rcases ne_cases g j with rfl | ⟨j, rfl⟩ <;>
          simp only [glue1_g, glue1_j]
        · simp
        · rw [HT_adj_left]; simp [(heB j).2]
        · rw [G.adj_comm, (HT H g ∅).adj_comm, HT_adj_left]; simp [(heB i).2]
        · rw [HT_adj_of_ne i.2 j.2]
          show G.Adj (e i) (e j) ↔ (del H g).Adj i j
          rw [hdel]; rfl
    · rintro ⟨a, e⟩ - ⟨a', e'⟩ - he
      simp only at he
      have ha : a = a' := by simpa [glue1_g] using congrFun he g
      subst ha
      have : e = e' := DFunLike.ext _ _ fun j => by simpa [glue1_j] using congrFun he j
      subst this; rfl
  rw [card_sigma] at hcard
  have hcard' : (∑ a ∈ A, ((I a).card : ℝ)) ≤ tau H g G A B ∅ := by exact_mod_cast hcard
  refine le_trans ?_ hcard'
  calc x ^ b * (x * B.card) ^ (k - 1) * A.card = ∑ _a ∈ A, x ^ b * (x * B.card) ^ (k - 1) := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ a ∈ A, ((I a).card : ℝ) := sum_le_sum fun a ha => ?_
  rw [hIc]
  refine le_trans ?_ (hi (Ba a) (filter_subset _ _) (hnon a ha))
  gcongr
  exact hnon a ha

/-- The vertices other than `g` and `h`. -/
abbrev J2 (g h : α) := {i : α // i ≠ g ∧ i ≠ h}

/-- Maps `ψ` of `α ∖ {g, h}` into `B` that are induced copies of `H` there. -/
noncomputable def Psi (H : SimpleGraph α) (g h : α) (G : SimpleGraph V) (B : Finset V) :
    Finset (J2 g h → V) :=
  univ.filter fun ψ => Function.Injective ψ ∧ (∀ j, ψ j ∈ B) ∧
    ∀ i j, (G.Adj (ψ i) (ψ j) ↔ H.Adj i j)

/-- Paper `U(ψ)`: vertices of `A` with the pattern of `g` in `HT H g T` towards `ψ`. -/
noncomputable def Uset (H : SimpleGraph α) (g h : α) (T : Finset α) (G : SimpleGraph V)
    (A : Finset V) (ψ : J2 g h → V) : Finset V :=
  A.filter fun u => ∀ j, (G.Adj u (ψ j) ↔ H.Adj g j ∧ j.1 ∈ T)

/-- Paper `V(ψ)`: vertices of `B` outside `ψ` with the pattern of `h` towards `ψ`. -/
noncomputable def Vset (H : SimpleGraph α) (g h : α) (G : SimpleGraph V) (B : Finset V)
    (ψ : J2 g h → V) : Finset V :=
  B.filter fun v => (∀ j, ψ j ≠ v) ∧ ∀ j, (G.Adj v (ψ j) ↔ H.Adj h j)

/-- `ψ` extended by `g ↦ u`, `h ↦ v`. -/
def glue (g h : α) (ψ : J2 g h → V) (u v : V) : α → V := fun i =>
  if hg : i = g then u else if hh : i = h then v else ψ ⟨i, hg, hh⟩

theorem glue_g {g h : α} (ψ : J2 g h → V) (u v : V) : glue g h ψ u v g = u := dif_pos rfl

theorem glue_h {g h : α} (hgh : g ≠ h) (ψ : J2 g h → V) (u v : V) : glue g h ψ u v h = v := by
  unfold glue; rw [dif_neg (Ne.symm hgh), dif_pos rfl]

theorem glue_j {g h : α} (ψ : J2 g h → V) (u v : V) (j : J2 g h) : glue g h ψ u v j = ψ j := by
  unfold glue; rw [dif_neg j.2.1, dif_neg j.2.2]

theorem J2_cases (g h i : α) : g = i ∨ h = i ∨ ∃ j : J2 g h, (j : α) = i := by
  by_cases hg : i = g
  · exact Or.inl hg.symm
  by_cases hh : i = h
  · exact Or.inr (Or.inl hh.symm)
  exact Or.inr (Or.inr ⟨⟨i, hg, hh⟩, rfl⟩)

theorem glue_injective {g h : α} (hgh : g ≠ h) {ψ : J2 g h → V} {u v : V}
    (hψ : Function.Injective ψ) (hu : ∀ j, ψ j ≠ u) (hv : ∀ j, ψ j ≠ v) (huv : u ≠ v) :
    Function.Injective (glue g h ψ u v) := by
  intro i j e
  rcases J2_cases g h i with rfl | rfl | ⟨i, rfl⟩ <;>
    rcases J2_cases g h j with rfl | rfl | ⟨j, rfl⟩ <;>
    simp only [glue_g, glue_h hgh, glue_j] at e
  all_goals first
    | rfl
    | exact absurd e huv
    | exact absurd e.symm huv
    | exact absurd e (hu _)
    | exact absurd e.symm (hu _)
    | exact absurd e (hv _)
    | exact absurd e.symm (hv _)
    | exact congrArg Subtype.val (hψ e)

theorem glue_adj {g h : α} (hgh : g ≠ h) {G : SimpleGraph V} {K : SimpleGraph α}
    {ψ : J2 g h → V} {u v : V} (hψ : ∀ i j : J2 g h, G.Adj (ψ i) (ψ j) ↔ K.Adj i j)
    (hu : ∀ j : J2 g h, G.Adj u (ψ j) ↔ K.Adj g j) (hv : ∀ j : J2 g h, G.Adj v (ψ j) ↔ K.Adj h j)
    (huv : G.Adj u v ↔ K.Adj g h) (i j : α) :
    G.Adj (glue g h ψ u v i) (glue g h ψ u v j) ↔ K.Adj i j := by
  rcases J2_cases g h i with rfl | rfl | ⟨i, rfl⟩ <;>
    rcases J2_cases g h j with rfl | rfl | ⟨j, rfl⟩ <;>
    simp only [glue_g, glue_h hgh, glue_j]
  all_goals first
    | exact huv
    | (rw [G.adj_comm, K.adj_comm]; exact huv)
    | exact hu _
    | (rw [G.adj_comm, K.adj_comm]; exact hu _)
    | exact hv _
    | (rw [G.adj_comm, K.adj_comm]; exact hv _)
    | exact hψ _ _
    | simp

/-- Adjacent pairs of `U(ψ) × V(ψ)` give copies of `H_{T + h}`. -/
theorem sum_cross_le_tau (H : SimpleGraph α) (g h : α) (G : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (T : Finset α) (hgh : H.Adj g h) :
    ∑ ψ ∈ Psi H g h G B, cross G (Uset H g h T G A ψ) (Vset H g h G B ψ) ≤
      tau H g G A B (insert h T) := by
  have hne : g ≠ h := H.ne_of_adj hgh
  have hS : ∑ ψ ∈ Psi H g h G B, cross G (Uset H g h T G A ψ) (Vset H g h G B ψ) =
      ((Psi H g h G B).sigma fun ψ => (Uset H g h T G A ψ ×ˢ Vset H g h G B ψ).filter
        fun p => G.Adj p.1 p.2).card := by
    rw [card_sigma]; rfl
  rw [hS]
  unfold tau
  refine card_le_card_of_injOn (fun p => glue g h p.1 p.2.1 p.2.2) ?_ ?_
  · rintro ⟨ψ, u, v⟩ hp
    simp only [mem_coe, mem_sigma, mem_filter, mem_product, Psi, Uset, Vset, mem_univ,
      true_and] at hp
    obtain ⟨⟨hψi, hψB, hψa⟩, ⟨⟨huA, hua⟩, hvB, hvψ, hva⟩, huv⟩ := hp
    have hψu : ∀ j, ψ j ≠ u := fun j e =>
      Finset.disjoint_left.mp hAB huA (by rw [← e]; exact hψB j)
    have hvu : u ≠ v := fun e => Finset.disjoint_left.mp hAB huA (by rw [e]; exact hvB)
    simp only [mem_coe, mem_filter, mem_univ, true_and]
    refine ⟨glue_injective hne hψi hψu hvψ hvu, by rw [glue_g]; exact huA, fun a ha => ?_,
      glue_adj hne ?_ ?_ ?_ ?_⟩
    · rcases J2_cases g h a with rfl | rfl | ⟨j, rfl⟩
      · exact absurd rfl ha
      · rw [glue_h hne]; exact hvB
      · rw [glue_j]; exact hψB j
    · intro i j; rw [hψa, HT_adj_of_ne i.2.1 j.2.1]
    · intro j; rw [hua, HT_adj_left, mem_insert, or_iff_right j.2.2]
    · intro j; rw [hva, HT_adj_of_ne (Ne.symm hne) j.2.1]
    · rw [HT_adj_left]; exact iff_of_true huv ⟨hgh, mem_insert_self _ _⟩
  · rintro ⟨ψ, u, v⟩ - ⟨ψ', u', v'⟩ - e
    simp only at e
    have hu : u = u' := by simpa [glue_g] using congrFun e g
    have hv : v = v' := by simpa [glue_h hne] using congrFun e h
    have hψ : ψ = ψ' := funext fun j => by simpa [glue_j] using congrFun e j
    subst hu hv hψ; rfl

/-- Every copy of `H_T` comes from a triple `(ψ, u, v)` with `u ∈ U(ψ)`, `v ∈ V(ψ)`. -/
theorem tau_le_sum (H : SimpleGraph α) (g h : α) (G : SimpleGraph V) (A B : Finset V)
    (T : Finset α) (hgh : g ≠ h) :
    tau H g G A B T ≤
      ∑ ψ ∈ Psi H g h G B, (Uset H g h T G A ψ).card * (Vset H g h G B ψ).card := by
  have hS : ∑ ψ ∈ Psi H g h G B, (Uset H g h T G A ψ).card * (Vset H g h G B ψ).card =
      ((Psi H g h G B).sigma fun ψ => Uset H g h T G A ψ ×ˢ Vset H g h G B ψ).card := by
    rw [card_sigma]; simp_rw [card_product]
  rw [hS]
  unfold tau
  refine card_le_card_of_injOn
    (fun f => (⟨fun j => f j, (f g, f h)⟩ : Σ _ : J2 g h → V, V × V)) ?_ ?_
  · intro f hf
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hf
    obtain ⟨hinj, hgA, hB, hadj⟩ := hf
    simp only [mem_coe, mem_sigma, mem_product, Psi, Uset, Vset, mem_filter, mem_univ, true_and]
    refine ⟨⟨fun i j e => Subtype.ext (hinj e), fun j => hB _ j.2.1, fun i j => ?_⟩,
      ⟨hgA, fun j => ?_⟩, hB h (Ne.symm hgh), fun j he => ?_, fun j => ?_⟩
    · rw [hadj, HT_adj_of_ne i.2.1 j.2.1]
    · rw [hadj, HT_adj_left]
    · exact j.2.2 (hinj he)
    · rw [hadj, HT_adj_of_ne (Ne.symm hgh) j.2.1]
  · intro f _ f' _ e
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    funext i
    rcases J2_cases g h i with rfl | rfl | ⟨j, rfl⟩
    · exact e2
    · exact e3
    · exact congrFun e1 j

theorem card_Psi_mul_le (H : SimpleGraph α) (g h : α) (G : SimpleGraph V) (B : Finset V)
    (hgh : g ≠ h) : (Psi H g h G B).card * B.card ≤ B.card ^ (Fintype.card α - 1) := by
  have hsub : Psi H g h G B ⊆ Fintype.piFinset fun _ : J2 g h => B := by
    intro ψ hψ
    rw [Fintype.mem_piFinset]
    exact (mem_filter.1 hψ).2.2.1
  have hc : Fintype.card (J2 g h) + 1 = Fintype.card α - 1 := by
    rw [Fintype.card_subtype]
    have e : (univ.filter fun i : α => i ≠ g ∧ i ≠ h) = (univ.erase g).erase h := by
      ext i; simp [and_comm]
    rw [e, card_erase_of_mem (mem_erase.2 ⟨Ne.symm hgh, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ]
    have h2 := card_le_univ ({g, h} : Finset α)
    rw [card_pair hgh] at h2
    omega
  calc (Psi H g h G B).card * B.card ≤ B.card ^ Fintype.card (J2 g h) * B.card := by
        gcongr
        calc _ ≤ _ := card_le_card hsub
          _ = _ := by rw [Fintype.card_piFinset, prod_const, card_univ]
    _ = _ := by rw [← pow_succ, hc]

/-- Averaging: if `∑ R < y ∑ P` and the bad indices carry at most half of `∑ P`, some good index
has `R ≤ 2 y P`. -/
theorem exists_good_of_sum {ι : Type*} (s : Finset ι) (P R : ι → ℝ) (good : ι → Prop) {y : ℝ}
    (hy : 0 ≤ y) (hlt : ∑ i ∈ s, R i < y * ∑ i ∈ s, P i) (hR : ∀ i ∈ s, 0 ≤ R i)
    (hbad : 2 * ∑ i ∈ s.filter (fun i => ¬ good i), P i ≤ ∑ i ∈ s, P i) :
    ∃ i ∈ s, good i ∧ R i ≤ 2 * y * P i := by
  by_contra hcon
  push_neg at hcon
  have hsplit := sum_filter_add_sum_filter_not s good P
  have hRs : ∑ i ∈ s.filter good, R i ≤ ∑ i ∈ s, R i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => hR i hi)
  have hgood : ∑ i ∈ s.filter good, 2 * y * P i ≤ ∑ i ∈ s.filter good, R i :=
    sum_le_sum fun i hi => (hcon i (mem_filter.1 hi).1 (mem_filter.1 hi).2).le
  rw [← mul_sum] at hgood
  nlinarith [mul_nonneg hy (show 0 ≤ 2 * ∑ i ∈ s.filter good, P i - ∑ i ∈ s, P i by linarith)]

/-- Not (ii) and the first `t` with `τ_t < y τ_{t-1}` along a chain of subsets. -/
theorem chain_step {ι : Type*} [DecidableEq ι] (f : Finset ι → ℝ) {y : ℝ} (hy : 0 ≤ y)
    (S : Finset ι) :
    y ^ S.card * f ∅ ≤ f S ∨ ∃ T w, w ∉ T ∧ insert w T ⊆ S ∧ f (insert w T) < y * f T ∧
      y ^ T.card * f ∅ ≤ f T := by
  induction S using Finset.induction_on with
  | empty => left; simp
  | insert w0 S0 hw0 ih =>
    rcases ih with ih | ⟨T, w, hT, hsub, hlt, hge⟩
    · by_cases hc : y * f S0 ≤ f (insert w0 S0)
      · left
        rw [card_insert_of_notMem hw0, pow_succ]
        calc y ^ S0.card * y * f ∅ = y * (y ^ S0.card * f ∅) := by ring
          _ ≤ y * f S0 := mul_le_mul_of_nonneg_left ih hy
          _ ≤ _ := hc
      · exact Or.inr ⟨S0, w0, hw0, subset_refl _, lt_of_not_ge hc, ih⟩
    · exact Or.inr ⟨T, w, hT, hsub.trans (subset_insert _ _), hlt, hge⟩

/-- The step `τ(T + h) < y τ(T)` with `τ(T) ≥ 2 z |A| |B|^(k-1)` gives (iii) of 2.4. -/
theorem step_iii (H : SimpleGraph α) (g h : α) (G : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (T : Finset α) (hgh : H.Adj g h) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hlt : (tau H g G A B (insert h T) : ℝ) < y * tau H g G A B T)
    (hbig : 2 * (z * A.card * (B.card : ℝ) ^ (Fintype.card α - 1)) ≤ tau H g G A B T) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, z * A.card ≤ A'.card ∧ z * B.card ≤ B'.card ∧
      (cross G A' B' : ℝ) ≤ 2 * y * A'.card * B'.card := by
  have hne : g ≠ h := H.ne_of_adj hgh
  set Ψ := Psi H g h G B
  set U := Uset H g h T G A
  set W := Vset H g h G B
  set P : (J2 g h → V) → ℝ := fun ψ => ((U ψ).card : ℝ) * (W ψ).card with hP
  set R : (J2 g h → V) → ℝ := fun ψ => (cross G (U ψ) (W ψ) : ℝ) with hR
  have h1 : ∑ ψ ∈ Ψ, R ψ ≤ tau H g G A B (insert h T) := by
    simp only [hR]; exact_mod_cast sum_cross_le_tau H g h G A B hAB T hgh
  have h2 : (tau H g G A B T : ℝ) ≤ ∑ ψ ∈ Ψ, P ψ := by
    simp only [hP]; exact_mod_cast tau_le_sum H g h G A B T hne
  have h3 : (Ψ.card : ℝ) * B.card ≤ (B.card : ℝ) ^ (Fintype.card α - 1) := by
    exact_mod_cast card_Psi_mul_le H g h G B hne
  set good : (J2 g h → V) → Prop := fun ψ => z * A.card ≤ (U ψ).card ∧ z * B.card ≤ (W ψ).card
  have hbadP : ∀ ψ ∈ Ψ.filter (fun ψ => ¬ good ψ), P ψ ≤ z * A.card * B.card := by
    intro ψ hψ
    have hb := (mem_filter.1 hψ).2
    have hU : ((U ψ).card : ℝ) ≤ A.card := by exact_mod_cast card_le_card (filter_subset _ _)
    have hW : ((W ψ).card : ℝ) ≤ B.card := by exact_mod_cast card_le_card (filter_subset _ _)
    simp only [good, not_and_or, not_le] at hb
    simp only [hP]
    rcases hb with hb | hb
    · calc ((U ψ).card : ℝ) * (W ψ).card ≤ (z * A.card) * B.card :=
            mul_le_mul hb.le hW (Nat.cast_nonneg _) (by positivity)
        _ = _ := rfl
    · calc ((U ψ).card : ℝ) * (W ψ).card ≤ A.card * (z * B.card) :=
            mul_le_mul hU hb.le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        _ = z * A.card * B.card := by ring
  have hbad : 2 * ∑ ψ ∈ Ψ.filter (fun ψ => ¬ good ψ), P ψ ≤ ∑ ψ ∈ Ψ, P ψ := by
    have hs : ∑ ψ ∈ Ψ.filter (fun ψ => ¬ good ψ), P ψ ≤ Ψ.card * (z * A.card * B.card) := by
      calc _ ≤ ∑ _ψ ∈ Ψ.filter (fun ψ => ¬ good ψ), z * A.card * B.card := sum_le_sum hbadP
        _ = (Ψ.filter (fun ψ => ¬ good ψ)).card * (z * A.card * B.card) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ Ψ.card * (z * A.card * B.card) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset _ _))
            (by positivity)
    have : (Ψ.card : ℝ) * (z * A.card * B.card) ≤ z * A.card * (B.card : ℝ) ^ (Fintype.card α - 1) := by
      calc (Ψ.card : ℝ) * (z * A.card * B.card) = z * A.card * (Ψ.card * B.card) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have hlt' : ∑ ψ ∈ Ψ, R ψ < y * ∑ ψ ∈ Ψ, P ψ :=
    lt_of_le_of_lt h1 (lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left h2 hy))
  obtain ⟨ψ, -, hg, hRψ⟩ := exists_good_of_sum Ψ P R good hy hlt'
    (fun ψ _ => Nat.cast_nonneg _) (by convert hbad)
  refine ⟨U ψ, filter_subset _ _, W ψ, filter_subset _ _, hg.1, hg.2, ?_⟩
  simpa [hR, hP, mul_assoc] using hRψ

/-- Counting lemma (BNSS 2.4, paper §3): if every vertex of `A` has `≥ x|B|` non-neighbours in a
disjoint `B`, then (i) some `B' ⊆ B` of size `≥ x|B|` has few copies of `H - g`, or (ii) there
are `≥ x^a |A||B|^(k-1)` copies of `H` with `g` in `A` and the rest in `B`, or (iii) large
`A' ⊆ A`, `B' ⊆ B` have edge density `≤ 2x^c` between them. Use it to grow a blowup of an
induced subgraph of `H` by one vertex, or to find a sparse pair. -/
theorem ind_or_sparse_pair_of_nonadj (H : SimpleGraph α) (g : α) (G : SimpleGraph V) (b c : ℕ) {x : ℝ} (hx0 : 0 < x)
    (hx : x ≤ 1 / 2) (A B : Finset V) (hAB : Disjoint A B)
    (hnon : ∀ a ∈ A, x * B.card ≤ ((B.filter fun v => ¬ G.Adj a v).card : ℝ)) :
    (∃ B' ⊆ B, x * B.card ≤ B'.card ∧
        (ind (del H g) G B' : ℝ) < x ^ b * (B'.card : ℝ) ^ (Fintype.card α - 1)) ∨
    x ^ (b + (1 + c) * Fintype.card α) * A.card * (B.card : ℝ) ^ (Fintype.card α - 1) ≤
        ind H G (A ∪ B) ∨
    (∃ A' ⊆ A, ∃ B' ⊆ B, x ^ (b + (1 + c) * Fintype.card α) * A.card ≤ A'.card ∧
        x ^ (b + (1 + c) * Fintype.card α) * B.card ≤ B'.card ∧
        (cross G A' B' : ℝ) ≤ 2 * x ^ c * A'.card * B'.card) := by
  set k := Fintype.card α with hk
  have hx1 : x ≤ 1 := by linarith
  by_cases hi : ∃ B' ⊆ B, x * B.card ≤ B'.card ∧
      (ind (del H g) G B' : ℝ) < x ^ b * (B'.card : ℝ) ^ (k - 1)
  · exact Or.inl hi
  push_neg at hi
  by_cases hii : x ^ (b + (1 + c) * k) * A.card * (B.card : ℝ) ^ (k - 1) ≤ ind H G (A ∪ B)
  · exact Or.inr (Or.inl hii)
  right; right
  push_neg at hii
  have h0 := tau_empty_ge H g G b hx0.le A B hAB hnon hi
  set M : ℝ := x ^ (b + (k - 1)) * A.card * (B.card : ℝ) ^ (k - 1) with hM
  have hMe : M = x ^ b * (x * B.card) ^ (k - 1) * A.card := by rw [hM, mul_pow, pow_add]; ring
  have hM0 : 0 ≤ M := by positivity
  have h0' : M ≤ tau H g G A B ∅ := by rw [hMe]; exact h0
  set f : Finset α → ℝ := fun T => (tau H g G A B T : ℝ) with hf
  have hxc : 0 ≤ x ^ c := by positivity
  -- `x^a |A| |B|^(k-1) ≤ (x^c)^n M / x` for `n ≤ k`
  have hpow : ∀ n : ℕ, n ≤ k → x ^ (b + (1 + c) * k) ≤ x ^ (b + (k - 1)) * (x ^ c) ^ n * x := by
    intro n hn
    have e : x ^ (b + (k - 1)) * (x ^ c) ^ n * x = x ^ (b + (k - 1) + c * n + 1) := by
      rw [← pow_mul, ← pow_add, ← pow_succ]
    rw [e]
    refine pow_le_pow_of_le_one hx0.le hx1 ?_
    have : c * n ≤ c * k := Nat.mul_le_mul_left c hn
    have : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨g⟩
    have : (1 + c) * k = k + c * k := by ring
    omega
  rcases chain_step f hxc (H.neighborFinset g) with hN | ⟨T, w, hwT, hsub, hlt, hge⟩
  · exfalso
    have hNk : (H.neighborFinset g).card ≤ k := card_le_univ _
    have h1 : x ^ (b + (1 + c) * k) * A.card * (B.card : ℝ) ^ (k - 1) ≤
        (x ^ c) ^ (H.neighborFinset g).card * M := by
      have := hpow _ hNk
      have hA : (0 : ℝ) ≤ A.card * (B.card : ℝ) ^ (k - 1) := by positivity
      calc _ = x ^ (b + (1 + c) * k) * (A.card * (B.card : ℝ) ^ (k - 1)) := by ring
        _ ≤ x ^ (b + (k - 1)) * (x ^ c) ^ (H.neighborFinset g).card * x *
            (A.card * (B.card : ℝ) ^ (k - 1)) := mul_le_mul_of_nonneg_right this hA
        _ = x * ((x ^ c) ^ (H.neighborFinset g).card * M) := by rw [hM]; ring
        _ ≤ 1 * ((x ^ c) ^ (H.neighborFinset g).card * M) :=
          mul_le_mul_of_nonneg_right hx1 (by positivity)
        _ = _ := one_mul _
    have h2 : (x ^ c) ^ (H.neighborFinset g).card * M ≤ f ∅ * (x ^ c) ^ (H.neighborFinset g).card := by
      rw [mul_comm (f ∅)]; exact mul_le_mul_of_nonneg_left h0' (by positivity)
    have h3 : (f (H.neighborFinset g) : ℝ) ≤ ind H G (A ∪ B) := by
      simp only [hf]; exact_mod_cast tau_le_ind H g G A B
    have : (x ^ c) ^ (H.neighborFinset g).card * f ∅ ≤ f (H.neighborFinset g) := hN
    nlinarith
  · have hgw : H.Adj g w := (mem_neighborFinset _ _ _).mp (hsub (mem_insert_self _ _))
    have hTk : T.card ≤ k := card_le_univ _
    refine step_iii H g w G A B hAB T hgw hxc (by positivity) hlt ?_
    have := hpow _ hTk
    have hA : (0 : ℝ) ≤ A.card * (B.card : ℝ) ^ (k - 1) := by positivity
    have hTM : (x ^ c) ^ T.card * M ≤ f T := by
      refine le_trans ?_ hge
      exact mul_le_mul_of_nonneg_left h0' (by positivity)
    calc 2 * (x ^ (b + (1 + c) * k) * A.card * (B.card : ℝ) ^ (k - 1))
        = 2 * (x ^ (b + (1 + c) * k) * (A.card * (B.card : ℝ) ^ (k - 1))) := by ring
      _ ≤ 2 * (x ^ (b + (k - 1)) * (x ^ c) ^ T.card * x * (A.card * (B.card : ℝ) ^ (k - 1))) := by
        gcongr
      _ = (2 * x) * ((x ^ c) ^ T.card * M) := by rw [hM]; ring
      _ ≤ 1 * ((x ^ c) ^ T.card * M) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (x ^ c) ^ T.card * M := one_mul _
      _ ≤ f T := hTM

end Counting

/-! ### Section 3: (4.3) and (4.4) blockades -/

section Blowup

variable {V : Type*} [Fintype V] [DecidableEq V] {α : Type u} [Fintype α] [DecidableEq α]

/-- Complementing both graphs keeps the number of induced copies. -/
theorem ind_compl (H : SimpleGraph α) (G : SimpleGraph V) (S : Finset V) :
    ind Hᶜ Gᶜ S = ind H G S := by
  unfold ind
  congr 1
  refine Finset.filter_congr fun f _ => ?_
  rw [comap_compl_embedding, compl_inj_iff]

/-- Deleting a vertex commutes with complementation. -/
theorem del_compl (H : SimpleGraph α) (g : α) : del Hᶜ g = (del H g)ᶜ :=
  comap_compl_embedding H (Function.Embedding.subtype _)

/-- The graph in which the parts `i` and `j` of a blowup of `H` must be sparse: `Gᶜ` for an
edge `ij` of `H`, `G` for a non-edge. -/
noncomputable def pat (H : SimpleGraph α) (G : SimpleGraph V) (i j : α) : SimpleGraph V :=
  if H.Adj i j then Gᶜ else G

theorem pat_symm (H : SimpleGraph α) (G : SimpleGraph V) (i j : α) :
    pat H G i j = pat H G j i := by
  simp only [pat, H.adj_comm]

/-- A blowup of `H[I]` in `S` with parts of size `t` in which every vertex of a part has at most
`D` wrong neighbours (in `pat`) in every other part. The bound is absolute, so shrinking parts
keeps it (paper: `(t_i, q_i)`-blowup with `q_i t_i = t/k` constant). -/
def PBlow (H : SimpleGraph α) (G : SimpleGraph V) (I : Finset α) (t : ℕ) (D : ℝ)
    (A : α → Finset V) (S : Finset V) : Prop :=
  (∀ i ∈ I, A i ⊆ S ∧ (A i).card = t) ∧
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j) ∧
    ∀ v ∈ A i, (((A j).filter ((pat H G i j).Adj v)).card : ℝ) ≤ D

theorem PBlow.empty (H : SimpleGraph α) (G : SimpleGraph V) (t : ℕ) (D : ℝ)
    (A : α → Finset V) (S : Finset V) : PBlow H G ∅ t D A S := by
  simp [PBlow]

/-- A `PBlow` of all of `H` with `D ≤ t/k` is a `(t, 1/k)`-blowup. -/
theorem PBlow.isBlowup {H : SimpleGraph α} {G : SimpleGraph V} {t : ℕ} {D : ℝ}
    {A : α → Finset V} {S : Finset V} (hA : PBlow H G univ t D A S)
    (hD : D ≤ t / Fintype.card α) : IsBlowup H G univ t (1 / Fintype.card α) A S := by
  refine ⟨hA.1, fun i hi j hj hij =>
    ⟨(hA.2 i hi j hj hij).1, fun hadj v hv => ?_, fun hadj v hv => ?_⟩⟩
  · have := (hA.2 i hi j hj hij).2 v hv
    simp only [pat, if_pos hadj] at this
    rw [(hA.1 j hj).2, show (1 / (Fintype.card α : ℝ)) * t = t / Fintype.card α by ring]
    refine le_trans ?_ hD
    convert this
  · have := (hA.2 i hi j hj hij).2 v hv
    simp only [pat, if_neg hadj] at this
    rw [(hA.1 j hj).2, show (1 / (Fintype.card α : ℝ)) * t = t / Fintype.card α by ring]
    refine le_trans ?_ hD
    convert this

/-- The three outcomes of 4.3. -/
def Out43 (H : SimpleGraph α) (g : α) (a₀ β γ : ℕ) (G : SimpleGraph V) (S : Finset V)
    (x : ℝ) : Prop :=
  (∃ A ⊆ S, x ^ β * S.card ≤ A.card ∧
      (ind (del H g) G A : ℝ) < x ^ a₀ * (A.card : ℝ) ^ (Fintype.card α - 1)) ∨
  x ^ γ * (S.card : ℝ) ^ Fintype.card α ≤ ind H G S ∨
  (∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧ x ^ β * S.card ≤ A.card ∧
      (S.card : ℝ) ≤ 2 * Fintype.card α * B.card ∧
      (SparseTo G x B A ∨ SparseTo Gᶜ x B A))

/-- One application of 2.4 to `(Y, Aj)` followed by two halvings by 4.1: either an outcome of
2.4 (i)/(ii), or `X ⊆ Y` with `x^a |Y| ≤ 2|X|` and `C ⊆ Aj` of size exactly `N` such that `X` is
`8x^c`-sparse to `C` (paper: claim (1) in the proof of 4.3). -/
theorem step_one (H : SimpleGraph α) (g : α) (G : SimpleGraph V) (b c N : ℕ) {x : ℝ}
    (hx0 : 0 < x) (hx : x ≤ 1 / 2) (Y Aj : Finset V) (hYA : Disjoint Y Aj)
    (hnon : ∀ v ∈ Y, x * Aj.card ≤ ((Aj.filter fun w => ¬ G.Adj v w).card : ℝ))
    (hN : 2 * (N : ℝ) ≤ x ^ (b + (1 + c) * Fintype.card α) * Aj.card) :
    (∃ B' ⊆ Aj, x * Aj.card ≤ B'.card ∧
        (ind (del H g) G B' : ℝ) < x ^ b * (B'.card : ℝ) ^ (Fintype.card α - 1)) ∨
    x ^ (b + (1 + c) * Fintype.card α) * Y.card * (Aj.card : ℝ) ^ (Fintype.card α - 1) ≤
        ind H G (Y ∪ Aj) ∨
    ∃ X ⊆ Y, x ^ (b + (1 + c) * Fintype.card α) * Y.card ≤ 2 * X.card ∧
      ∃ C ⊆ Aj, C.card = N ∧ SparseTo G (8 * x ^ c) X C := by
  rcases ind_or_sparse_pair_of_nonadj H g G b c hx0 hx Y Aj hYA hnon with h | h | ⟨A', hA', B', hB', hA'c, hB'c, hcr⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  right; right
  have hxc : 0 ≤ x ^ c := by positivity
  obtain ⟨B'', hB'', hB''c, hsp⟩ := exists_half_sparseTo G (c := 2 * x ^ c) (by positivity) B' A'
    (by rw [cross_comm]; linarith)
  have hNB : N ≤ B''.card := by
    have : (N : ℝ) ≤ B''.card := by linarith
    exact_mod_cast this
  obtain ⟨C, hC, hCc⟩ := exists_subset_card_eq hNB
  have hspC : SparseTo G (4 * x ^ c) C A' := fun v hv => by
    have := hsp v (hC hv); linarith
  obtain ⟨X, hX, hXc, hspX⟩ := exists_half_sparseTo G (c := 4 * x ^ c) (by positivity) A' C
    (by rw [cross_comm]; have := cross_le_of_sparseTo hspC; linarith)
  refine ⟨X, hX.trans hA', by linarith, C, hC.trans (hB''.trans hB'), hCc, ?_⟩
  have e : (8 : ℝ) * x ^ c = 2 * (4 * x ^ c) := by ring
  rw [e]; exact hspX

/-- `step_one` in the pattern graph `pat H G h j` (for an edge `hj`, apply it to `Hᶜ, Gᶜ`). -/
theorem step_pat (H : SimpleGraph α) (g h j : α) (G : SimpleGraph V) (b c N : ℕ) {x : ℝ}
    (hx0 : 0 < x) (hx : x ≤ 1 / 2) (Y Aj : Finset V) (hYA : Disjoint Y Aj)
    (hnon : ∀ v ∈ Y, x * Aj.card < ((Aj.filter ((pat H G h j)ᶜ.Adj v)).card : ℝ))
    (hN : 2 * (N : ℝ) ≤ x ^ (b + (1 + c) * Fintype.card α) * Aj.card) :
    (∃ B' ⊆ Aj, x * Aj.card ≤ B'.card ∧
        (ind (del H g) G B' : ℝ) < x ^ b * (B'.card : ℝ) ^ (Fintype.card α - 1)) ∨
    x ^ (b + (1 + c) * Fintype.card α) * Y.card * (Aj.card : ℝ) ^ (Fintype.card α - 1) ≤
        ind H G (Y ∪ Aj) ∨
    ∃ X ⊆ Y, x ^ (b + (1 + c) * Fintype.card α) * Y.card ≤ 2 * X.card ∧
      ∃ C ⊆ Aj, C.card = N ∧ SparseTo (pat H G h j) (8 * x ^ c) X C := by
  by_cases hhj : H.Adj h j
  · have hp : pat H G h j = Gᶜ := by simp [pat, hhj]
    rw [hp] at hnon ⊢
    have := step_one Hᶜ g Gᶜ b c N hx0 hx Y Aj hYA ?_ hN
    · simpa only [del_compl, ind_compl] using this
    · intro v hv
      refine (hnon v hv).le.trans ?_
      exact_mod_cast card_le_card fun w hw => by
        simp only [mem_filter, compl_adj] at hw ⊢
        tauto
  · have hp : pat H G h j = G := by simp [pat, hhj]
    rw [hp] at hnon ⊢
    refine step_one H g G b c N hx0 hx Y Aj hYA (fun v hv => (hnon v hv).le.trans ?_) hN
    exact_mod_cast card_le_card fun w hw => by
      simp only [mem_filter] at hw ⊢
      exact ⟨hw.1, ((compl_adj G v w).1 hw.2).2⟩

/-- Shrinking along a finite index set: if for each `j ∈ I` every large enough `Y ⊆ Z` either
gives `P` or has `X ⊆ Y` with `s|Y| ≤ |X|` and `Q j X`, then `P` or some `Y ⊆ Z` with
`s^|I| |Z| ≤ |Y|` has `Q j Y` for all `j ∈ I` (`Q` closed under subsets). -/
theorem fold_shrink {ι : Type*} [DecidableEq ι] (I : Finset ι) (Z : Finset V) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (P : Prop) (Q : ι → Finset V → Prop)
    (hQ : ∀ j X X', X' ⊆ X → Q j X → Q j X')
    (hstep : ∀ j ∈ I, ∀ Y ⊆ Z, s ^ I.card * Z.card ≤ Y.card →
      P ∨ ∃ X ⊆ Y, s * Y.card ≤ X.card ∧ Q j X) :
    P ∨ ∃ Y ⊆ Z, s ^ I.card * Z.card ≤ Y.card ∧ ∀ j ∈ I, Q j Y := by
  have key : ∀ J ⊆ I, P ∨ ∃ Y ⊆ Z, s ^ J.card * Z.card ≤ Y.card ∧ ∀ j ∈ J, Q j Y := by
    intro J
    induction J using Finset.induction_on with
    | empty => intro _; right; exact ⟨Z, subset_refl _, by simp, by simp⟩
    | insert j J hj ih =>
      intro hJI
      rcases ih ((subset_insert _ _).trans hJI) with hP | ⟨Y, hYZ, hYc, hQY⟩
      · exact Or.inl hP
      have hle : s ^ I.card ≤ s ^ J.card :=
        pow_le_pow_of_le_one hs0 hs1 (card_le_card ((subset_insert _ _).trans hJI))
      have hZ : (0 : ℝ) ≤ Z.card := Nat.cast_nonneg _
      rcases hstep j (hJI (mem_insert_self _ _)) Y hYZ
          (le_trans (mul_le_mul_of_nonneg_right hle hZ) hYc) with hP | ⟨X, hXY, hXc, hQX⟩
      · exact Or.inl hP
      right
      refine ⟨X, hXY.trans hYZ, ?_, ?_⟩
      · rw [card_insert_of_notMem hj, pow_succ]
        calc s ^ J.card * s * Z.card = s * (s ^ J.card * Z.card) := by ring
          _ ≤ s * Y.card := mul_le_mul_of_nonneg_left hYc hs0
          _ ≤ X.card := hXc
      · intro j' hj'
        rcases mem_insert.mp hj' with rfl | hj'
        · exact hQX
        · exact hQ j' Y X hXY (hQY j' hj')
  exact key I (subset_refl _)

/-- (4.3) one extension step: from a `PBlow` of `H[I]` with parts of size `T` and `h ∉ I`, an
outcome of 4.3 or a `PBlow` of `H[I + h]` with parts of size `T'` (same `D`). The numeric
hypotheses are checked in `consts43`. -/
theorem ext_step (H : SimpleGraph α) (g : α) (a₀ β γ c : ℕ) (G : SimpleGraph V)
    (S : Finset V) {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) {I : Finset α} {h : α} (hh : h ∉ I)
    (hIk : I.card < Fintype.card α) {T T' : ℕ} {D : ℝ} {A : α → Finset V}
    (hA : PBlow H G I T D A S)
    (hT : x ^ β * S.card ≤ x * T)
    (hL : 4 * (Fintype.card α * T : ℝ) ≤ S.card)
    (hQ1 : 4 * (T' : ℝ) ≤ x ^ (a₀ + (1 + c) * Fintype.card α) * T)
    (hQ2 : 16 * x ^ c * T' ≤ D)
    (hQ3 : (T' : ℝ) ≤
      (x ^ (a₀ + (1 + c) * Fintype.card α) / 2) ^ Fintype.card α * (S.card / 4))
    (hQ5 : x ^ γ * (S.card : ℝ) ^ Fintype.card α ≤ x ^ (a₀ + (1 + c) * Fintype.card α) *
        ((x ^ (a₀ + (1 + c) * Fintype.card α) / 2) ^ Fintype.card α * (S.card / 4)) *
        (T : ℝ) ^ (Fintype.card α - 1)) :
    Out43 H g a₀ β γ G S x ∨ ∃ A' : α → Finset V, PBlow H G (insert h I) T' D A' S := by
  set k := Fintype.card α with hk
  set a := a₀ + (1 + c) * k with ha
  set n := S.card with hn
  have hx1 : x ≤ 1 := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_le _).trans_lt hIk
  set L := I.biUnion A with hLdef
  have hAL : ∀ j ∈ I, A j ⊆ L := fun j hj v hv => mem_biUnion.mpr ⟨j, hj, hv⟩
  have hAcard : ∀ j ∈ I, ((A j).card : ℝ) = T := fun j hj => by rw [(hA.1 j hj).2]
  set M : α → Finset V := fun j => (S \ L).filter fun v =>
    (((A j).filter ((pat H G h j)ᶜ.Adj v)).card : ℝ) ≤ x * (A j).card with hMdef
  by_cases h3 : ∃ j ∈ I, (n : ℝ) ≤ 2 * k * (M j).card
  · obtain ⟨j, hj, hM⟩ := h3
    left; right; right
    refine ⟨A j, (hA.1 j hj).1, M j, (filter_subset _ _).trans sdiff_subset, ?_, ?_, hM, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hv hvM
      exact (Finset.mem_sdiff.mp (mem_filter.mp hvM).1).2 (hAL j hj hv)
    · rw [hAcard j hj]
      have : x * (T : ℝ) ≤ T := mul_le_of_le_one_left (Nat.cast_nonneg _) hx1
      linarith
    · have hsp : SparseTo (pat H G h j)ᶜ x (M j) (A j) := fun v hv => by
        have := (mem_filter.mp hv).2
        convert this
      by_cases hhj : H.Adj h j
      · left
        have hp : (pat H G h j)ᶜ = G := by simp [pat, hhj]
        rwa [hp] at hsp
      · right
        have hp : pat H G h j = G := by simp [pat, hhj]
        rwa [hp] at hsp
  push_neg at h3
  set Z := (S \ L) \ I.biUnion M with hZdef
  have hZS : Z ⊆ S := sdiff_subset.trans sdiff_subset
  have hZA : ∀ j ∈ I, Disjoint Z (A j) := fun j hj => by
    rw [Finset.disjoint_left]
    intro v hv hvA
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2 (hAL j hj hvA)
  have hZM : ∀ j ∈ I, ∀ v ∈ Z,
      x * (A j).card < (((A j).filter ((pat H G h j)ᶜ.Adj v)).card : ℝ) := by
    intro j hj v hv
    have hv' := Finset.mem_sdiff.mp hv
    by_contra hcon
    push_neg at hcon
    exact hv'.2 (mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hv'.1, hcon⟩⟩)
  have hZc : (n : ℝ) / 4 ≤ Z.card := by
    have h1 : n ≤ (S \ L).card + L.card := card_le_card_sdiff_add_card
    have h2 : (S \ L).card ≤ Z.card + (I.biUnion M).card := card_le_card_sdiff_add_card
    have h3' : L.card ≤ ∑ j ∈ I, (A j).card := card_biUnion_le
    have h4 : (I.biUnion M).card ≤ ∑ j ∈ I, (M j).card := card_biUnion_le
    have h3'' : (∑ j ∈ I, ((A j).card : ℝ)) = I.card * T := by
      rw [sum_congr rfl hAcard, sum_const, nsmul_eq_mul]
    have h4' : 2 * k * (∑ j ∈ I, ((M j).card : ℝ)) ≤ I.card * n := by
      rw [mul_sum]
      calc _ ≤ ∑ _j ∈ I, (n : ℝ) := sum_le_sum fun j hj => (h3 j hj).le
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have hIk' : (I.card : ℝ) ≤ k := by exact_mod_cast hIk.le
    have hLr : (L.card : ℝ) ≤ k * T := by
      have : (L.card : ℝ) ≤ ∑ j ∈ I, ((A j).card : ℝ) := by exact_mod_cast h3'
      rw [h3''] at this
      exact this.trans (mul_le_mul_of_nonneg_right hIk' (Nat.cast_nonneg _))
    have hMr : 2 * k * ((I.biUnion M).card : ℝ) ≤ k * n := by
      have : ((I.biUnion M).card : ℝ) ≤ ∑ j ∈ I, ((M j).card : ℝ) := by exact_mod_cast h4
      calc 2 * k * ((I.biUnion M).card : ℝ) ≤ 2 * k * ∑ j ∈ I, ((M j).card : ℝ) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ I.card * n := h4'
        _ ≤ k * n := mul_le_mul_of_nonneg_right hIk' (Nat.cast_nonneg _)
    have hMr' : ((I.biUnion M).card : ℝ) ≤ n / 2 := by
      have : k * (2 * ((I.biUnion M).card : ℝ)) ≤ k * n := by linarith
      have := le_of_mul_le_mul_left this hk0
      linarith
    have h1' : (n : ℝ) ≤ (S \ L).card + L.card := by exact_mod_cast h1
    have h2' : ((S \ L).card : ℝ) ≤ Z.card + (I.biUnion M).card := by exact_mod_cast h2
    linarith
  set s : ℝ := x ^ a / 2 with hs
  have hxa : 0 ≤ x ^ a := by positivity
  have hxa1 : x ^ a ≤ 1 := pow_le_one₀ hx0.le hx1
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by rw [hs]; linarith
  have hsk : s ^ k * (n / 4) ≤ s ^ I.card * Z.card := by
    calc s ^ k * (n / 4) ≤ s ^ I.card * (n / 4) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs0 hs1 hIk.le) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hZc (by positivity)
  have hfold := fold_shrink I Z hs0 hs1 (Out43 H g a₀ β γ G S x)
    (fun j X => ∃ C ⊆ A j, C.card = 2 * T' ∧ SparseTo (pat H G h j) (8 * x ^ c) X C)
    (fun j X X' hX ⟨C, hC, hCc, hsp⟩ => ⟨C, hC, hCc, fun v hv => hsp v (hX hv)⟩)
    (fun j hj Y hYZ hYc => by
      rcases step_pat H g h j G a₀ c (2 * T') hx0 hx Y (A j)
          (disjoint_of_subset_left hYZ (hZA j hj)) (fun v hv => hZM j hj v (hYZ hv))
          (by rw [hAcard j hj]; push_cast; linarith) with h1 | h2 | ⟨X, hXY, hXc, hQ⟩
      · left; left
        obtain ⟨B', hB', hB'c, hind⟩ := h1
        refine ⟨B', hB'.trans (hA.1 j hj).1, ?_, hind⟩
        rw [hAcard j hj] at hB'c; linarith
      · left; right; left
        have hYS : Y ∪ A j ⊆ S := union_subset (hYZ.trans hZS) (hA.1 j hj).1
        have hi := ind_mono H G hYS
        rw [hAcard j hj] at h2
        have hY : s ^ k * (n / 4) ≤ Y.card := hsk.trans hYc
        calc x ^ γ * (n : ℝ) ^ k ≤ x ^ a * (s ^ k * (n / 4)) * (T : ℝ) ^ (k - 1) := hQ5
          _ ≤ x ^ a * Y.card * (T : ℝ) ^ (k - 1) := by gcongr
          _ ≤ ind H G (Y ∪ A j) := h2
          _ ≤ ind H G S := by exact_mod_cast hi
      · right
        exact ⟨X, hXY, by rw [hs]; linarith, hQ⟩)
  rcases hfold with hP | ⟨Y, hYZ, hYc, hQY⟩
  · exact Or.inl hP
  right
  choose! C hCA hCc hCs using hQY
  have hTY : T' ≤ Y.card := by
    have : (T' : ℝ) ≤ Y.card := hQ3.trans (hsk.trans hYc)
    exact_mod_cast this
  obtain ⟨Dh, hDhY, hDhc⟩ := exists_subset_card_eq hTY
  have hE : ∀ j ∈ I, ∃ E ⊆ C j, E.card = T' ∧ SparseTo (pat H G h j) (16 * x ^ c) E Dh := by
    intro j hj
    have hsp : SparseTo (pat H G h j) (8 * x ^ c) Dh (C j) := fun v hv => hCs j hj v (hDhY hv)
    obtain ⟨C', hC', hC'c, hsp'⟩ := exists_half_sparseTo (pat H G h j) (c := 8 * x ^ c)
      (by positivity) (C j) Dh
      (by rw [cross_comm]; have := cross_le_of_sparseTo hsp; linarith)
    have : T' ≤ C'.card := by
      have h1 : ((C j).card : ℝ) ≤ 2 * C'.card := hC'c
      rw [hCc j hj] at h1; push_cast at h1
      have : (T' : ℝ) ≤ C'.card := by linarith
      exact_mod_cast this
    obtain ⟨E, hE, hEc⟩ := exists_subset_card_eq this
    exact ⟨E, hE.trans hC', hEc, fun v hv => by have := hsp' v (hE hv); linarith⟩
  choose! E hEC hEc hEs using hE
  have hDhZ : Dh ⊆ Z := hDhY.trans hYZ
  have hEA : ∀ j ∈ I, E j ⊆ A j := fun j hj => (hEC j hj).trans (hCA j hj)
  refine ⟨fun i => if i = h then Dh else E i, ?_, ?_⟩
  · intro i hi
    by_cases hih : i = h
    · simp only [if_pos hih]; exact ⟨hDhZ.trans hZS, hDhc⟩
    · have hi' : i ∈ I := (mem_insert.mp hi).resolve_left hih
      simp only [if_neg hih]
      exact ⟨(hEA i hi').trans (hA.1 i hi').1, hEc i hi'⟩
  · intro i hi j hj hij
    by_cases hih : i = h
    · have hjh : j ≠ h := fun e => hij (hih.trans e.symm)
      have hj' : j ∈ I := (mem_insert.mp hj).resolve_left hjh
      simp only [if_pos hih, if_neg hjh]
      subst hih
      refine ⟨disjoint_of_subset_left hDhZ (disjoint_of_subset_right (hEA j hj') (hZA j hj')),
        fun v hv => ?_⟩
      calc (((E j).filter ((pat H G i j).Adj v)).card : ℝ)
          ≤ ((C j).filter ((pat H G i j).Adj v)).card := by
            exact_mod_cast card_le_card (filter_subset_filter _ (hEC j hj'))
        _ ≤ 8 * x ^ c * (C j).card := hCs j hj' v (hDhY hv)
        _ = 16 * x ^ c * T' := by rw [hCc j hj']; push_cast; ring
        _ ≤ D := hQ2
    · have hi' : i ∈ I := (mem_insert.mp hi).resolve_left hih
      simp only [if_neg hih]
      by_cases hjh : j = h
      · simp only [if_pos hjh]
        subst hjh
        refine ⟨disjoint_of_subset_left (hEA i hi') (disjoint_of_subset_right hDhZ (hZA i hi').symm),
          fun v hv => ?_⟩
        rw [pat_symm]
        calc _ ≤ 16 * x ^ c * Dh.card := hEs i hi' v hv
          _ = 16 * x ^ c * T' := by rw [hDhc]
          _ ≤ D := hQ2
      · have hj' : j ∈ I := (mem_insert.mp hj).resolve_left hjh
        simp only [if_neg hjh]
        have hAij := hA.2 i hi' j hj' hij
        refine ⟨disjoint_of_subset_left (hEA i hi') (disjoint_of_subset_right (hEA j hj') hAij.1),
          fun v hv => ?_⟩
        calc _ ≤ (((A j).filter ((pat H G i j).Adj v)).card : ℝ) := by
              exact_mod_cast card_le_card (filter_subset_filter _ (hEA j hj'))
          _ ≤ D := hAij.2 v (hEA i hi' hv)

/-- The small case of 4.3: if `x^β |S| ≤ 1`, then (2) (for `|H| = 1`) or (3) with `|A| = 1`. -/
theorem small43 (H : SimpleGraph α) (g : α) (a₀ β γ : ℕ) (G : SimpleGraph V) (S : Finset V)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hS : 2 ≤ S.card) (hγ : β ≤ γ)
    (hsmall : x ^ β * S.card ≤ 1) : Out43 H g a₀ β γ G S x := by
  obtain ⟨a, ha⟩ : S.Nonempty := card_pos.mp (by omega)
  by_cases hk : Fintype.card α = 1
  · right; left
    have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hk.le
    let f : α ↪ V := ⟨fun _ => a, fun i j _ => Subsingleton.elim i j⟩
    have hf : f ∈ univ.filter fun f : α ↪ V => (∀ b, f b ∈ S) ∧ H = G.comap f := by
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun _ => ha, ?_⟩
      ext i j
      rw [Subsingleton.elim i j]
      simp
    have h1 : 1 ≤ ind H G S := card_pos.mpr ⟨f, hf⟩
    rw [hk, pow_one]
    calc x ^ γ * S.card ≤ x ^ β * S.card :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx0.le hx1 hγ) (Nat.cast_nonneg _)
      _ ≤ 1 := hsmall
      _ ≤ _ := by exact_mod_cast h1
  · right; right
    have hk2 : 2 ≤ Fintype.card α := by
      have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨g⟩
      omega
    set P := (S.erase a).filter (G.Adj a) with hPdef
    set Q := (S.erase a).filter (fun v => ¬ G.Adj a v) with hQdef
    have hPQ : P.card + Q.card = S.card - 1 := by
      rw [hPdef, hQdef, card_filter_add_card_filter_not, card_erase_of_mem ha]
    have hk2' : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hk2
    have hA1 : x ^ β * S.card ≤ (({a} : Finset V).card : ℝ) := by
      rw [card_singleton]; simpa using hsmall
    have haS : ({a} : Finset V) ⊆ S := singleton_subset_iff.mpr ha
    by_cases hP : S.card ≤ 2 * P.card + 1
    · refine ⟨{a}, haS, P, (filter_subset _ _).trans (erase_subset _ _), ?_, hA1, ?_, Or.inr ?_⟩
      · rw [disjoint_singleton_left]
        intro h
        exact (mem_erase.mp (mem_filter.mp h).1).1 rfl
      · have h1 : (S.card : ℝ) ≤ 2 * P.card + 1 := by exact_mod_cast hP
        have hS' : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
        have := mul_le_mul_of_nonneg_right hk2' (Nat.cast_nonneg P.card)
        nlinarith
      · intro v hv
        have hav : G.Adj a v := (mem_filter.mp hv).2
        refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ x * _)
        norm_cast
        simp [filter_eq_empty_iff, hav.symm]
    · have hQ : S.card ≤ 2 * Q.card + 1 := by omega
      refine ⟨{a}, haS, Q, (filter_subset _ _).trans (erase_subset _ _), ?_, hA1, ?_, Or.inl ?_⟩
      · rw [disjoint_singleton_left]
        intro h
        exact (mem_erase.mp (mem_filter.mp h).1).1 rfl
      · have h1 : (S.card : ℝ) ≤ 2 * Q.card + 1 := by exact_mod_cast hQ
        have hS' : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
        have := mul_le_mul_of_nonneg_right hk2' (Nat.cast_nonneg Q.card)
        nlinarith
      · intro v hv
        have hav : ¬ G.Adj a v := (mem_filter.mp hv).2
        refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ x * _)
        norm_cast
        have hva : ¬ G.Adj v a := fun h' => hav h'.symm
        simp [filter_eq_empty_iff, hva]

end Blowup

/-- The exponents `r` of 4.3 counted from the top: `R43 a₀ k (k - i)` is the paper's `r_i`
(`r_k = 0`, `r_i = r_{i+1} + a₀ + (r_{i+1} + 3) k + 1`; the paper has `+ 2k + 1 + (k+1) r_{i+1}`). -/
def R43 (a₀ k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => R43 a₀ k n + a₀ + (R43 a₀ k n + 3) * k + 1

theorem R43_mono (a₀ k : ℕ) {i j : ℕ} (h : i ≤ j) : R43 a₀ k i ≤ R43 a₀ k j :=
  monotone_nat_of_le_succ (fun n => by rw [R43]; omega) h

/-- (4.3) the real-number bookkeeping of one step: part sizes `T = ⌈x^e n⌉₊`,
`T' = ⌈x^e' n⌉₊`, `D = x^E n / k`, exponent `a` of 2.4 with `c`. -/
theorem consts43 {k : ℕ} (hk : 1 ≤ k) {x n : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / (8 * k))
    (hn : 0 ≤ n) {e e' a c E β γ : ℕ} (hbig : 1 < x ^ β * n) (he1 : 1 ≤ e) (he : e ≤ E)
    (hβ : β = E + 1) (he' : e' = e + a + 1) (he'E : e' ≤ E) (hc : e' + c = E + 2)
    (hδ : (a + 1) * k + 1 ≤ e') (hγ : a + (a + 1) * k + 1 + β * k ≤ γ) :
    x ^ β * n ≤ x * ⌈x ^ e * n⌉₊ ∧
    4 * ((k : ℝ) * ⌈x ^ e * n⌉₊) ≤ n ∧
    4 * (⌈x ^ e' * n⌉₊ : ℝ) ≤ x ^ a * ⌈x ^ e * n⌉₊ ∧
    16 * x ^ c * ⌈x ^ e' * n⌉₊ ≤ x ^ E * n / k ∧
    (⌈x ^ e' * n⌉₊ : ℝ) ≤ (x ^ a / 2) ^ k * (n / 4) ∧
    x ^ γ * n ^ k ≤ x ^ a * ((x ^ a / 2) ^ k * (n / 4)) * (⌈x ^ e * n⌉₊ : ℝ) ^ (k - 1) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h8kx : 8 * k * x ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hx; linarith
  have hx8 : x ≤ 1 / 8 := by nlinarith
  have hx1 : x ≤ 1 := by linarith
  have pw : ∀ {p q : ℕ}, p ≤ q → x ^ q ≤ x ^ p := fun h => pow_le_pow_of_le_one hx0.le hx1 h
  have hβE : x ^ β = x ^ E * x := by rw [hβ, pow_succ]
  have hEn : 1 ≤ x ^ E * n := by
    have : x ^ β * n ≤ x ^ E * n := by
      rw [hβE]
      have := mul_le_mul_of_nonneg_left hx1 (mul_nonneg (pow_pos hx0 E).le hn)
      nlinarith
    linarith
  have ceil2 : ∀ t : ℝ, 1 ≤ t → (⌈t⌉₊ : ℝ) ≤ 2 * t := fun t ht => by
    have := Nat.ceil_lt_add_one (show 0 ≤ t by linarith); linarith
  have hte : x ^ E * n ≤ x ^ e * n := mul_le_mul_of_nonneg_right (pw he) hn
  have hte' : x ^ E * n ≤ x ^ e' * n := mul_le_mul_of_nonneg_right (pw he'E) hn
  have hT1 := Nat.le_ceil (x ^ e * n)
  have hT2 := ceil2 _ (hEn.trans hte)
  have hT'2 := ceil2 _ (hEn.trans hte')
  have hxe' : x ^ e' = x ^ e * x ^ a * x := by rw [he', pow_succ, pow_add]
  have hxa : x ^ (a + 1) ≤ x ^ a / 2 := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left (show x ≤ 1 / 2 by linarith) (pow_pos hx0 a).le
    linarith
  have hpk : x ^ ((a + 1) * k) ≤ (x ^ a / 2) ^ k := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hxa k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc x ^ β * n = x * (x ^ E * n) := by rw [hβE]; ring
      _ ≤ x * (x ^ e * n) := mul_le_mul_of_nonneg_left hte hx0.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hT1 hx0.le
  · have h0 : x ^ e ≤ x := by simpa using pw he1
    have h1 : (k : ℝ) * ⌈x ^ e * n⌉₊ ≤ k * (2 * (x * n)) :=
      mul_le_mul_of_nonneg_left (hT2.trans (by nlinarith)) hk0.le
    have h2 := mul_le_mul_of_nonneg_right h8kx hn
    nlinarith
  · have hp : 0 ≤ x ^ e * x ^ a * n := by positivity
    calc 4 * (⌈x ^ e' * n⌉₊ : ℝ) ≤ 8 * (x ^ e' * n) := by linarith
      _ = (8 * x) * (x ^ e * x ^ a * n) := by rw [hxe']; ring
      _ ≤ 1 * (x ^ e * x ^ a * n) := mul_le_mul_of_nonneg_right (by linarith) hp
      _ = x ^ a * (x ^ e * n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hT1 (by positivity)
  · have hce : x ^ c * x ^ e' = x ^ E * x ^ 2 := by
      rw [← pow_add, ← pow_add, add_comm c, hc]
    have h32 : 32 * k * x ^ 2 ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left h8kx (by positivity : (0 : ℝ) ≤ 4 * x)]
    rw [le_div_iff₀ hk0]
    have hEn0 : 0 ≤ x ^ E * n := by linarith
    calc 16 * x ^ c * ⌈x ^ e' * n⌉₊ * k ≤ 16 * x ^ c * (2 * (x ^ e' * n)) * k := by gcongr
      _ = (32 * k * x ^ 2) * (x ^ E * n) := by
        rw [show (16 : ℝ) * x ^ c * (2 * (x ^ e' * n)) * k = 32 * k * (x ^ c * x ^ e') * n by ring,
          hce]
        ring
      _ ≤ 1 * (x ^ E * n) := mul_le_mul_of_nonneg_right h32 hEn0
      _ = _ := one_mul _
  · have hxe : x ^ e' ≤ x ^ ((a + 1) * k) * x := by rw [← pow_succ]; exact pw hδ
    have h8 := mul_le_mul_of_nonneg_left hx8 (mul_nonneg (pow_pos hx0 ((a + 1) * k)).le hn)
    calc (⌈x ^ e' * n⌉₊ : ℝ) ≤ 2 * (x ^ e' * n) := hT'2
      _ ≤ 2 * (x ^ ((a + 1) * k) * x * n) := by gcongr
      _ ≤ x ^ ((a + 1) * k) * (n / 4) := by nlinarith
      _ ≤ _ := by gcongr
  · have hn4 : x * n ≤ n / 4 := by nlinarith
    have hTk : (x ^ e * n) ^ (k - 1) ≤ (⌈x ^ e * n⌉₊ : ℝ) ^ (k - 1) :=
      pow_le_pow_left₀ (by positivity) hT1 _
    have hexp : x ^ γ ≤ x ^ (a + (a + 1) * k + 1 + e * (k - 1)) := by
      apply pw
      have : e * (k - 1) ≤ β * k := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hid : x ^ (a + (a + 1) * k + 1 + e * (k - 1)) * n ^ k =
        x ^ a * x ^ ((a + 1) * k) * (x * n) * (x ^ e * n) ^ (k - 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [mul_pow, ← pow_mul]
      ring
    calc x ^ γ * n ^ k ≤ x ^ (a + (a + 1) * k + 1 + e * (k - 1)) * n ^ k :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
      _ = x ^ a * x ^ ((a + 1) * k) * (x * n) * (x ^ e * n) ^ (k - 1) := hid
      _ ≤ x ^ a * (x ^ a / 2) ^ k * (n / 4) * (⌈x ^ e * n⌉₊ : ℝ) ^ (k - 1) := by gcongr
      _ = _ := by ring

/-- (4.3) the last step: `x^γ n^k ≤ (T/k)^k` for `T ≥ x^E n`, `γ ≥ (E+1) k`. -/
theorem final43 {k : ℕ} (hk : 1 ≤ k) {x n : ℝ} (hx0 : 0 < x) (hxk : x ≤ 1 / k) (hx1 : x ≤ 1)
    (hn : 0 ≤ n) {E γ T : ℕ} (hγ : (E + 1) * k ≤ γ) (hT : x ^ E * n ≤ T) :
    x ^ γ * n ^ k ≤ ((T : ℝ) / k) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : x ^ (E + 1) * n ≤ T / k := by
    rw [pow_succ, le_div_iff₀ hk0]
    have : x * k ≤ 1 := by rwa [le_div_iff₀ hk0] at hxk
    calc x ^ E * x * n * k = (x * k) * (x ^ E * n) := by ring
      _ ≤ 1 * (x ^ E * n) := mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ T := by linarith
  calc x ^ γ * n ^ k ≤ x ^ ((E + 1) * k) * n ^ k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx0.le hx1 hγ) (by positivity)
    _ = (x ^ (E + 1) * n) ^ k := by rw [mul_pow, pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 k

/-- Blowup trichotomy (BNSS 4.3): for `0 < x ≤ 1/(8k)` and `S` with `|S| ≥ 2`, either some
`A ⊆ S` of size `≥ x^β|S|` has few copies of `H - g`, or `S` has `≥ x^γ|S|^k` induced copies of
`H`, or there are disjoint `A, B ⊆ S` (`|A| ≥ x^β|S|`, `|B| ≥ |S|/(2k)`) with `B` `x`-sparse to
`A` in `G` or in `Gᶜ`. The induction step behind polynomial-in-`x` Erdős–Hajnal-type bounds. -/
theorem few_copies_or_many_or_sparse_pair {α : Type u} [Fintype α] [DecidableEq α] (H : SimpleGraph α) (g : α) (a₀ : ℕ) :
    ∃ β γ : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (S : Finset W)
      (x : ℝ), 0 < x → x ≤ 1 / (8 * Fintype.card α) → 2 ≤ S.card →
      (∃ A ⊆ S, x ^ β * S.card ≤ A.card ∧
          (ind (del H g) G A : ℝ) < x ^ a₀ * (A.card : ℝ) ^ (Fintype.card α - 1)) ∨
      x ^ γ * (S.card : ℝ) ^ Fintype.card α ≤ ind H G S ∨
      (∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧ x ^ β * S.card ≤ A.card ∧
          (S.card : ℝ) ≤ 2 * Fintype.card α * B.card ∧
          (SparseTo G x B A ∨ SparseTo Gᶜ x B A)) := by
  set k := Fintype.card α with hk
  have hk1 : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨g⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = R43 a₀ k k := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (ρ + 1) * k := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = ρ + P + 1 := ⟨_, rfl⟩
  obtain ⟨BK, hBK⟩ : ∃ BK, BK = (E + 1) * k := ⟨_, rfl⟩
  refine ⟨E + 1, ρ + P + 1 + BK, ?_⟩
  intro W _ _ G S x hx0 hx hS
  show Out43 H g a₀ (E + 1) (ρ + P + 1 + BK) G S x
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hxk : x ≤ 1 / k := hx.trans (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hx1 : x ≤ 1 := hxk.trans (by rw [div_le_one (by linarith)]; exact hk1r)
  have hx2 : x ≤ 1 / 2 := hx.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hγβ : E + 1 ≤ ρ + P + 1 + BK := by
    have : E + 1 ≤ BK := by rw [hBK]; exact Nat.le_mul_of_pos_right _ hk1
    omega
  by_cases hsmall : x ^ (E + 1) * (S.card : ℝ) ≤ 1
  · exact small43 H g a₀ _ _ G S hx0 hx1 hS hγβ hsmall
  push_neg at hsmall
  have hRle : ∀ j ≤ k, R43 a₀ k j ≤ ρ := fun j hj => hρ ▸ R43_mono a₀ k hj
  have key : ∀ m ≤ k, Out43 H g a₀ (E + 1) (ρ + P + 1 + BK) G S x ∨
      ∃ I : Finset α, I.card = m ∧ ∃ A : α → Finset W,
        PBlow H G I ⌈x ^ (E - R43 a₀ k (k - m)) * S.card⌉₊ (x ^ E * S.card / k) A S := by
    intro m
    induction m with
    | zero => intro _; exact Or.inr ⟨∅, card_empty, fun _ => ∅, PBlow.empty _ _ _ _ _ _⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with hO | ⟨I, hIc, A, hA⟩
      · exact Or.inl hO
      obtain ⟨h, -, hh⟩ := exists_mem_notMem_of_card_lt_card (s := I) (t := univ)
        (by rw [card_univ, hIc]; omega)
      obtain ⟨r', hr'⟩ : ∃ r', r' = R43 a₀ k (k - (m + 1)) := ⟨_, rfl⟩
      obtain ⟨a, ha⟩ : ∃ a, a = a₀ + (1 + (r' + 2)) * k := ⟨_, rfl⟩
      have hR : R43 a₀ k (k - m) = r' + a + 1 := by
        have e1 : k - m = (k - (m + 1)) + 1 := by omega
        rw [e1, R43, ← hr', ha]; ring
      have hRm := hRle (k - m) (by omega)
      have hr'le : r' ≤ ρ := hr' ▸ hRle (k - (m + 1)) (by omega)
      have hak : (a + 1) * k ≤ P := by rw [hP]; exact Nat.mul_le_mul_right _ (by omega)
      have hcs := consts43 hk1 hx0 hx (Nat.cast_nonneg S.card) (e := E - R43 a₀ k (k - m))
        (e' := E - R43 a₀ k (k - (m + 1))) (a := a) (c := r' + 2) (E := E) (β := E + 1)
        (γ := ρ + P + 1 + BK) hsmall (by omega) (by omega) rfl (by omega) (by omega)
        (by omega) (by omega) (by omega)
      rw [ha] at hcs
      rcases ext_step H g a₀ (E + 1) (ρ + P + 1 + BK) (r' + 2) G S hx0 hx2 hh
          (by rw [hIc]; omega) hA hcs.1 hcs.2.1 hcs.2.2.1 hcs.2.2.2.1 hcs.2.2.2.2.1
          hcs.2.2.2.2.2 with hO | ⟨A', hA'⟩
      · exact Or.inl hO
      · exact Or.inr ⟨insert h I, by rw [card_insert_of_notMem hh, hIc], A', hA'⟩
  rcases key k le_rfl with hO | ⟨I, hIc, A, hA⟩
  · exact hO
  right; left
  have hIu : I = univ := eq_univ_of_card I hIc
  subst hIu
  simp only [Nat.sub_self, R43, Nat.sub_zero] at hA
  have hT := Nat.le_ceil (x ^ E * (S.card : ℝ))
  have hb := ind_ge_of_blowup H G _ A S
    (hA.isBlowup (div_le_div_of_nonneg_right hT (by positivity)))
  exact (final43 hk1 hx0 hxk hx1 (Nat.cast_nonneg _) (by omega) hT).trans hb

section Blockade44

variable {V : Type*} [Fintype V] [DecidableEq V] {α : Type u} [Fintype α] [DecidableEq α]

/-- `0 < x ≤ 1/(8k)` forces `k ≥ 1` and `x ≤ 1/8`. -/
theorem small_x {k : ℕ} {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / (8 * k)) : 1 ≤ k ∧ x ≤ 1 / 8 := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; norm_num at hx; linarith
  · refine ⟨hk, hx.trans (one_div_le_one_div_of_le (by norm_num) ?_)⟩
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith

/-- Subsets of a sparse set stay sparse. -/
theorem SparseTo.mono_left {G : SimpleGraph V} {x : ℝ} {A A' B : Finset V} (h : SparseTo G x A B)
    (hA : A' ⊆ A) : SparseTo G x A' B := fun a ha => h a (hA ha)

/-- A restricted blockade in `S` is one in every `S' ⊇ S`. -/
theorem IsRestrictedBlockade.mono_set {G : SimpleGraph V} {x : ℝ} {L w : ℕ} {B : ℕ → Finset V}
    {S S' : Finset V} (h : IsRestrictedBlockade G x L w B S) (hS : S ⊆ S') :
    IsRestrictedBlockade G x L w B S' :=
  ⟨fun i hi => ⟨(h.1 i hi).1.trans hS, (h.1 i hi).2⟩, h.2.1, h.2.2⟩

/-- Keep the first `L'` blocks of a restricted blockade, with a width `w'` they all have. -/
theorem IsRestrictedBlockade.take {G : SimpleGraph V} {x : ℝ} {L L' w w' : ℕ}
    {B : ℕ → Finset V} {S : Finset V} (h : IsRestrictedBlockade G x L w B S) (hL : L' ≤ L)
    (hw : ∀ i < L', w' ≤ (B i).card) : IsRestrictedBlockade G x L' w' B S := by
  refine ⟨fun i hi => ⟨(h.1 i (by omega)).1, hw i hi⟩, fun i j hij hj => h.2.1 i j hij (by omega),
    fun i hi => ?_⟩
  rcases h.2.2 i (by omega) with h' | h'
  · exact Or.inl fun j hij hj => h' j hij (by omega)
  · exact Or.inr fun j hij hj => h' j hij (by omega)

/-- (4.4) Concatenation: the blocks `B 0, …, B (m-1)` of a restricted blockade `B 0, …, B m`,
followed by a restricted blockade inside its last block `B m`, form a restricted blockade. -/
theorem IsRestrictedBlockade.append {G : SimpleGraph V} {x : ℝ} {m L w w' : ℕ}
    {B C : ℕ → Finset V} {S : Finset V} (hB : IsRestrictedBlockade G x (m + 1) 0 B S)
    (hC : IsRestrictedBlockade G x L w' C (B m)) (hw : ∀ i < m, w ≤ (B i).card) (hw' : w ≤ w') :
    IsRestrictedBlockade G x (m + L) w (fun i => if i < m then B i else C (i - m)) S := by
  have hCB : ∀ i < L, C i ⊆ B m := fun i hi => (hC.1 i hi).1
  have hBm : B m ⊆ S := (hB.1 m (by omega)).1
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_, fun i hi => ?_⟩
  · by_cases him : i < m
    · simp only [him, if_true]; exact ⟨(hB.1 i (by omega)).1, hw i him⟩
    · simp only [him, if_false]
      exact ⟨(hCB _ (by omega)).trans hBm, hw'.trans (hC.1 _ (by omega)).2⟩
  · by_cases hjm : j < m
    · simp only [hjm, show i < m by omega, if_true]; exact hB.2.1 i j hij (by omega)
    · by_cases him : i < m
      · simp only [him, hjm, if_true, if_false]
        exact (hB.2.1 i m him (by omega)).mono_right (hCB _ (by omega))
      · simp only [him, hjm, if_false]
        exact hC.2.1 _ _ (by omega) (by omega)
  · by_cases him : i < m
    · simp only [him, if_true]
      have key : ∀ G' : SimpleGraph V, (∀ j, i < j → j < m + 1 → SparseTo G' x (B j) (B i)) →
          ∀ j, i < j → j < m + L →
            SparseTo G' x (if j < m then B j else C (j - m)) (B i) := by
        intro G' h j hij hj
        by_cases hjm : j < m
        · simp only [hjm, if_true]; exact h j hij (by omega)
        · simp only [hjm, if_false]
          exact (h m him (by omega)).mono_left (hCB _ (by omega))
      rcases hB.2.2 i (by omega) with h | h
      · exact Or.inl (key G h)
      · exact Or.inr (key Gᶜ h)
    · simp only [him, if_false]
      have key : ∀ G' : SimpleGraph V,
          (∀ j, i - m < j → j < L → SparseTo G' x (C j) (C (i - m))) →
          ∀ j, i < j → j < m + L →
            SparseTo G' x (if j < m then B j else C (j - m)) (C (i - m)) := by
        intro G' h j hij hj
        simp only [show ¬ j < m by omega, if_false]
        exact h _ (by omega) (by omega)
      rcases hC.2.2 (i - m) (by omega) with h | h
      · exact Or.inl (key G h)
      · exact Or.inr (key Gᶜ h)

/-- With no vertices, `H` has the empty copy. -/
theorem one_le_ind_of_isEmpty [IsEmpty α] (H : SimpleGraph α) (G : SimpleGraph V)
    (S : Finset V) : 1 ≤ ind H G S := by
  unfold ind
  refine Finset.card_pos.mpr ⟨Function.Embedding.ofIsEmpty, ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun a => isEmptyElim a, by ext a; exact isEmptyElim a⟩

/-- (4.4) `(2k)^m x^(2d) ≤ 1` for `m < 2 log (1/x)` and `d = ⌈log (2k)⌉₊`. -/
theorem pow_mul_pow_le_one {k m : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : 0 < x)
    (hm : (m : ℝ) < 2 * Real.log (1 / x)) :
    (2 * k : ℝ) ^ m * x ^ (2 * ⌈Real.log (2 * k)⌉₊) ≤ 1 := by
  set d := ⌈Real.log (2 * k)⌉₊
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2k : (0 : ℝ) < 2 * k := by positivity
  have h1 : (2 * k : ℝ) ≤ exp d := (Real.log_le_iff_le_exp h2k).mp (Nat.le_ceil _)
  have h2 : exp (m : ℝ) * x ^ 2 ≤ 1 := by
    have : exp (m : ℝ) ≤ exp (2 * Real.log (1 / x)) := (exp_lt_exp.mpr hm).le
    rw [show 2 * Real.log (1 / x) = Real.log ((1 / x) ^ 2) by rw [Real.log_pow]; norm_num,
      exp_log (by positivity)] at this
    calc exp (m : ℝ) * x ^ 2 ≤ (1 / x) ^ 2 * x ^ 2 := by gcongr
      _ = 1 := by field_simp
  calc (2 * k : ℝ) ^ m * x ^ (2 * d) ≤ exp d ^ m * x ^ (2 * d) := by gcongr
    _ = (exp (m : ℝ) * x ^ 2) ^ d := by
        rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_comm (m : ℝ) (d : ℝ)]
    _ ≤ 1 := pow_le_one₀ (by positivity) h2

/-- The conclusion of 4.4 for `H` with constants `k₁`, `k₂`. -/
def Out44 (H : SimpleGraph α) (k₁ k₂ : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (S : Finset W)
      (x : ℝ), 0 < x → x ≤ 1 / (8 * Fintype.card α) →
      (ind H G S : ℝ) < x ^ k₁ * (S.card : ℝ) ^ Fintype.card α →
      ∃ L : ℕ, 2 * Real.log (1 / x) ≤ L ∧ ∃ B : ℕ → Finset W,
        IsRestrictedBlockade G x L ⌊x ^ k₂ * S.card⌋₊ B S

/-- (4.4) The induction step: 4.4 for `H - g` gives 4.4 for `H` (with 4.3, `a₀ = k₁'`). -/
theorem step44 (H : SimpleGraph α) (g : α) {k₁' k₂' : ℕ} (ih : Out44 (del H g) k₁' k₂') :
    ∃ k₁ k₂ : ℕ, Out44 H k₁ k₂ := by
  obtain ⟨β, γ, h43⟩ := few_copies_or_many_or_sparse_pair H g k₁'
  have hcard : Fintype.card {a // a ≠ g} = Fintype.card α - 1 := by
    simp [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  set k := Fintype.card α with hk
  have hk1 : 1 ≤ k := Fintype.card_pos_iff.mpr ⟨g⟩
  set d := ⌈Real.log (2 * k)⌉₊ with hd
  refine ⟨γ + 2 * d * k, k₂' + β + 2 * d + 1, ?_⟩
  intro W _ _ G S x hx0 hx hind
  set n := S.card with hn
  set K₂ := k₂' + β + 2 * d + 1 with hK₂
  have hx8 := (small_x hx0 hx).2
  have hx1 : x ≤ 1 := by linarith
  by_cases hw0 : x ^ K₂ * n < 1
  · refine ⟨⌈2 * Real.log (1 / x)⌉₊, Nat.le_ceil _, fun _ => ∅, ?_⟩
    rw [Nat.floor_eq_zero.mpr hw0]
    exact ⟨fun i _ => ⟨empty_subset _, by simp⟩, fun i j _ _ => disjoint_empty_left _,
      fun i _ => Or.inl fun j _ _ a ha => absurd ha (notMem_empty a)⟩
  push_neg at hw0
  have hfl : ∀ {c : ℕ}, x ^ K₂ * n ≤ c → ⌊x ^ K₂ * n⌋₊ ≤ c := fun h => Nat.floor_le_of_le h
  have hpow : x ^ K₂ * n ≤ x ^ (k₂' + β) * (x ^ (2 * d) * n) := by
    rw [← mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hx0.le hx1 (by omega)) (by positivity)
  have hstep : ∀ m (B : ℕ → Finset W), IsRestrictedBlockade G x (m + 1) 0 B S →
      (∀ i < m, x ^ K₂ * n ≤ (B i).card) → (n : ℝ) ≤ (2 * k) ^ m * (B m).card →
      (m : ℝ) < 2 * Real.log (1 / x) →
      (∃ L : ℕ, 2 * Real.log (1 / x) ≤ L ∧ ∃ B : ℕ → Finset W,
        IsRestrictedBlockade G x L ⌊x ^ K₂ * n⌋₊ B S) ∨
      ∃ B' : ℕ → Finset W, IsRestrictedBlockade G x (m + 1 + 1) 0 B' S ∧
        (∀ i < m + 1, x ^ K₂ * n ≤ (B' i).card) ∧
        (n : ℝ) ≤ (2 * k) ^ (m + 1) * (B' (m + 1)).card := by
    intro m B hB hBw hBm hm
    have hT : x ^ (2 * d) * n ≤ (B m).card := by
      have := pow_mul_pow_le_one hk1 hx0 hm
      calc x ^ (2 * d) * n ≤ x ^ (2 * d) * ((2 * k) ^ m * (B m).card) := by gcongr
        _ = ((2 * k : ℝ) ^ m * x ^ (2 * d)) * (B m).card := by ring
        _ ≤ 1 * (B m).card := by gcongr
        _ = _ := one_mul _
    have hT2 : 2 ≤ (B m).card := by
      have hle : x ^ K₂ ≤ x ^ (2 * d + 1) := pow_le_pow_of_le_one hx0.le hx1 (by omega)
      have h' : (2 : ℝ) ≤ (B m).card := by
        calc (2 : ℝ) ≤ 2 * (x ^ K₂ * n) := by linarith
          _ ≤ 2 * (x ^ (2 * d + 1) * n) := by gcongr
          _ = (2 * x) * (x ^ (2 * d) * n) := by ring
          _ ≤ 1 * (x ^ (2 * d) * n) := by gcongr; linarith
          _ ≤ _ := by linarith
      exact_mod_cast h'
    rcases h43 G (B m) x hx0 hx hT2 with ⟨A, hAT, hAc, hAind⟩ | h2 |
        ⟨A, hAT, B', hB'T, hdisj, hAc, hB'c, hsp⟩
    · -- (1): 4.4 for `H - g` inside `A`
      left
      by_cases hk2 : 1 < k
      · have hx' : x ≤ 1 / (8 * Fintype.card {a // a ≠ g}) := by
          rw [hcard]
          refine hx.trans (one_div_le_one_div_of_le ?_ ?_)
          · have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            positivity
          · have : ((k - 1 : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le k 1)
            linarith
        obtain ⟨L, hL, C, hC⟩ := ih G A x hx0 hx' (by rw [hcard]; exact hAind)
        refine ⟨m + L, by push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)], _,
          hB.append (hC.mono_set hAT) (fun i hi => hfl (hBw i hi)) (Nat.floor_le_floor ?_)⟩
        calc x ^ K₂ * n ≤ x ^ (k₂' + β) * (x ^ (2 * d) * n) := hpow
          _ ≤ x ^ (k₂' + β) * (B m).card := by gcongr
          _ = x ^ k₂' * (x ^ β * (B m).card) := by rw [pow_add]; ring
          _ ≤ x ^ k₂' * A.card := by gcongr
      · exfalso
        have hk1' : k = 1 := by omega
        haveI : IsEmpty {a // a ≠ g} := Fintype.card_eq_zero_iff.mp (by omega)
        have h1 : (1 : ℝ) ≤ ind (del H g) G A := by
          exact_mod_cast one_le_ind_of_isEmpty (del H g) G A
        rw [hk1', Nat.sub_self, pow_zero, mul_one] at hAind
        have : x ^ k₁' ≤ 1 := pow_le_one₀ hx0.le hx1
        linarith
    · -- (2) contradicts the hypothesis
      exfalso
      have hm' := ind_mono H G ((hB.1 m (by omega)).1)
      have : x ^ (γ + 2 * d * k) * (n : ℝ) ^ k ≤ x ^ γ * ((B m).card : ℝ) ^ k := by
        calc x ^ (γ + 2 * d * k) * (n : ℝ) ^ k = x ^ γ * (x ^ (2 * d) * n) ^ k := by
              rw [mul_pow, ← pow_mul, pow_add]; ring
          _ ≤ x ^ γ * ((B m).card : ℝ) ^ k := by gcongr
      have : (ind H G (B m) : ℝ) ≤ ind H G S := by exact_mod_cast hm'
      linarith
    · -- (3) a longer restricted blockade
      right
      have hC : IsRestrictedBlockade G x 2 0 (fun i => if i = 0 then A else B') (B m) := by
        refine ⟨fun i hi => ?_, fun i j hij hj => ?_, fun i hi => ?_⟩
        · interval_cases i <;> simp [hAT, hB'T]
        · obtain rfl : i = 0 := by omega
          obtain rfl : j = 1 := by omega
          simpa using hdisj
        · interval_cases i
          · rcases hsp with h | h
            · refine Or.inl fun j hij hj => ?_
              obtain rfl : j = 1 := by omega
              simpa using h
            · refine Or.inr fun j hij hj => ?_
              obtain rfl : j = 1 := by omega
              simpa using h
          · exact Or.inl fun j hij hj => by omega
      refine ⟨_, hB.append hC (w := 0) (fun i _ => Nat.zero_le _) le_rfl, fun i hi => ?_, ?_⟩
      · by_cases him : i < m
        · simp only [him, if_true]; exact hBw i him
        · rw [show i = m by omega]
          simp only [lt_irrefl, if_false, Nat.sub_self, if_true]
          calc x ^ K₂ * n ≤ x ^ (k₂' + β) * (x ^ (2 * d) * n) := hpow
            _ ≤ x ^ β * (x ^ (2 * d) * n) := mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one hx0.le hx1 (by omega)) (by positivity)
            _ ≤ x ^ β * (B m).card := by gcongr
            _ ≤ A.card := hAc
      · simp only [show ¬ m + 1 < m by omega, if_false, show m + 1 - m = 1 by omega,
          one_ne_zero]
        calc (n : ℝ) ≤ (2 * k) ^ m * (B m).card := hBm
          _ ≤ (2 * k) ^ m * (2 * k * B'.card) := by gcongr
          _ = (2 * k) ^ (m + 1) * B'.card := by ring
  have hmain : ∀ m, (∃ L : ℕ, 2 * Real.log (1 / x) ≤ L ∧ ∃ B : ℕ → Finset W,
        IsRestrictedBlockade G x L ⌊x ^ K₂ * n⌋₊ B S) ∨
      ∃ B : ℕ → Finset W, IsRestrictedBlockade G x (m + 1) 0 B S ∧
        (∀ i < m, x ^ K₂ * n ≤ (B i).card) ∧ (n : ℝ) ≤ (2 * k) ^ m * (B m).card := by
    intro m
    induction m with
    | zero =>
      refine Or.inr ⟨fun _ => S, ⟨fun i _ => ⟨subset_refl _, Nat.zero_le _⟩,
        fun i j hij hj => by omega, fun i _ => Or.inl fun j hij hj => by omega⟩,
        fun i hi => by omega, by simp only [pow_zero, one_mul]; exact le_rfl⟩
    | succ m ihm =>
      rcases ihm with hG | ⟨B, hB, hBw, hBm⟩
      · exact Or.inl hG
      by_cases hm : (m : ℝ) < 2 * Real.log (1 / x)
      · exact hstep m B hB hBw hBm hm
      · exact Or.inl ⟨m, not_lt.mp hm, B, hB.take (by omega) fun i hi => hfl (hBw i hi)⟩
  rcases hmain ⌈2 * Real.log (1 / x)⌉₊ with hG | ⟨B, hB, hBw, -⟩
  · exact hG
  · exact ⟨_, Nat.le_ceil _, B, hB.take (by omega) fun i hi => hfl (hBw i hi)⟩

/-- (4.4) by induction on the number of vertices. -/
theorem exists_restrictedBlockade_aux (N : ℕ) : ∀ {α : Type u} [Fintype α] [DecidableEq α] (H : SimpleGraph α),
    Fintype.card α = N → ∃ k₁ k₂ : ℕ, Out44 H k₁ k₂ := by
  induction N with
  | zero =>
    intro α _ _ H hN
    refine ⟨0, 0, fun G S x hx0 hx _ => ?_⟩
    exact absurd (small_x hx0 hx).1 (by omega)
  | succ N ih =>
    intro α _ _ H hN
    obtain ⟨g⟩ : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    have hcard : Fintype.card {a // a ≠ g} = N := by
      simp [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hN]
    obtain ⟨k₁', k₂', h'⟩ := ih (del H g) hcard
    exact step44 H g h'

/-- (5.1) A subsequence of the blocks of a restricted blockade, on which the later blocks are
sparse in one graph `G'`, is a blockade in `G'`. -/
theorem exists_blockade_of_subseq {G' : SimpleGraph V} {x : ℝ} {L w : ℕ} {B : ℕ → Finset V}
    {S : Finset V} (hB : ∀ i < L, B i ⊆ S ∧ w ≤ (B i).card)
    (hdisj : ∀ i j, i < j → j < L → Disjoint (B i) (B j)) (P : Finset ℕ)
    (hP : ∀ i ∈ P, i < L) (hsp : ∀ i ∈ P, ∀ j, i < j → j < L → SparseTo G' x (B j) (B i)) :
    ∃ B' : ℕ → Finset V, IsBlockade G' x P.card w B' S := by
  refine ⟨fun j => if h : j < P.card then B (P.orderEmbOfFin rfl ⟨j, h⟩) else ∅,
    fun i hi => ?_, fun i j hij hj => ?_⟩
  · simp only [hi, dif_pos]
    exact hB _ (hP _ (P.orderEmbOfFin_mem rfl _))
  · have hi : i < P.card := by omega
    simp only [hi, hj, dif_pos]
    have hlt : P.orderEmbOfFin rfl ⟨i, hi⟩ < P.orderEmbOfFin rfl ⟨j, hj⟩ :=
      (P.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr hij)
    have hjL := hP _ (P.orderEmbOfFin_mem rfl ⟨j, hj⟩)
    exact ⟨hdisj _ _ hlt hjL, hsp _ (P.orderEmbOfFin_mem rfl _) _ hlt hjL⟩

end Blockade44

/-- Restricted blockades from few copies (BNSS 4.4): if `S` has fewer than `x^k₁|S|^k` induced
copies of `H` (`0 < x ≤ 1/(8k)`), then `S` has an `x`-restricted blockade of length
`≥ 2 log(1/x)` and width `⌊x^k₂|S|⌋`. -/
theorem exists_restrictedBlockade_of_ind_lt {α : Type u} [Fintype α] [DecidableEq α] (H : SimpleGraph α) :
    ∃ k₁ k₂ : ℕ, ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (S : Finset W)
      (x : ℝ), 0 < x → x ≤ 1 / (8 * Fintype.card α) →
      (ind H G S : ℝ) < x ^ k₁ * (S.card : ℝ) ^ Fintype.card α →
      ∃ L : ℕ, 2 * Real.log (1 / x) ≤ L ∧ ∃ B : ℕ → Finset W,
        IsRestrictedBlockade G x L ⌊x ^ k₂ * S.card⌋₊ B S :=
  exists_restrictedBlockade_aux _ H rfl

/-- Induced-`H`-free sets are divisive (BNSS 5.1): a blockade of length `≥ log(1/x)` and width
`⌊x^d|S|⌋`, sparse (`x`) in `G` or in `Gᶜ`, for every `0 < x ≤ 1/(8k)`. -/
theorem exists_divisive {α : Type u} [Fintype α] [DecidableEq α] (H : SimpleGraph α) :
    ∃ d : ℕ, 0 < d ∧ Divisive H d := by
  obtain ⟨k₁, k₂, h44⟩ := exists_restrictedBlockade_of_ind_lt H
  refine ⟨k₂ + 1, Nat.succ_pos _, ?_⟩
  intro W _ _ G S x hx0 hx hS hfree
  have hind : (ind H G S : ℝ) < x ^ k₁ * (S.card : ℝ) ^ Fintype.card α := by
    rw [(freeOn_iff_ind_eq_zero H G S).mp hfree, Nat.cast_zero]
    have : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    positivity
  obtain ⟨L, hL, B, hB⟩ := h44 G S x hx0 hx hind
  have hx1 : x ≤ 1 := by linarith [(small_x hx0 hx).2]
  have hw : ∀ i < L, B i ⊆ S ∧ ⌊x ^ (k₂ + 1) * S.card⌋₊ ≤ (B i).card := fun i hi =>
    ⟨(hB.1 i hi).1, (Nat.floor_le_floor (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hx0.le hx1 (by omega)) (Nat.cast_nonneg _))).trans (hB.1 i hi).2⟩
  set p : ℕ → Prop := fun i => ∀ j, i < j → j < L → SparseTo G x (B j) (B i)
  have hPQ := Finset.card_filter_add_card_filter_not (s := range L) p
  rw [card_range] at hPQ
  have hL' : ∀ (P : Finset ℕ), L ≤ 2 * P.card → Real.log (1 / x) ≤ P.card := fun P h => by
    have : (L : ℝ) ≤ 2 * P.card := by exact_mod_cast h
    linarith
  rcases le_total L (2 * ((range L).filter p).card) with h | h
  · obtain ⟨B', hB'⟩ := exists_blockade_of_subseq hw hB.2.1 ((range L).filter p)
      (fun i hi => mem_range.mp (mem_filter.mp hi).1) fun i hi => (mem_filter.mp hi).2
    exact ⟨_, hL' _ h, B', Or.inl hB'⟩
  · obtain ⟨B', hB'⟩ := exists_blockade_of_subseq (G' := Gᶜ) hw hB.2.1
      ((range L).filter fun i => ¬ p i)
      (fun i hi => mem_range.mp (mem_filter.mp hi).1) fun i hi =>
        (hB.2.2 i (mem_range.mp (mem_filter.mp hi).1)).resolve_left (mem_filter.mp hi).2
    exact ⟨_, hL' _ (by omega), B', Or.inr hB'⟩

/-! ### Section 4: (5.2) density increment -/

section Increment

variable {V : Type*} [Fintype V] [DecidableEq V] {α : Type u} [Fintype α] [DecidableEq α]

/-- `pairs G S ≤ |S| (|S| - 1)` (as reals), and the right side is nonnegative. -/
theorem pairs_le_card_mul (G : SimpleGraph V) (S : Finset V) :
    (pairs G S : ℝ) ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) ∧
      0 ≤ (S.card : ℝ) * ((S.card : ℝ) - 1) := by
  have hsum := pairs_add_pairs_compl G S
  have hN : ((S.card * (S.card - 1) : ℕ) : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos S.card with h0 | h0
    · simp [h0]
    · rw [Nat.cast_mul, Nat.cast_sub h0]; simp
  have hle : pairs G S ≤ S.card * (S.card - 1) := by omega
  refine ⟨?_, ?_⟩
  · rw [← hN]; exact_mod_cast hle
  · rw [← hN]; exact Nat.cast_nonneg _

theorem dp_one (H : SimpleGraph α) (G : SimpleGraph V) {m ε₁ ε₂ : ℝ} (h : 1 ≤ ε₁ ∨ 1 ≤ ε₂) :
    DP H G m ε₁ ε₂ 1 := by
  intro F _ _
  refine ⟨F, subset_rfl, by simp, ?_⟩
  rcases h with h | h
  · left
    obtain ⟨h1, h2⟩ := pairs_le_card_mul G F
    unfold Sparse; nlinarith
  · right
    obtain ⟨h1, h2⟩ := pairs_le_card_mul Gᶜ F
    unfold Sparse; nlinarith

/-- `DP` is symmetric under complementing `H` and `G` (swapping `ε₁` and `ε₂`). -/
theorem DP.compl {H : SimpleGraph α} {G : SimpleGraph V} {m ε₁ ε₂ β : ℝ}
    (h : DP H G m ε₁ ε₂ β) : DP Hᶜ Gᶜ m ε₂ ε₁ β := by
  intro F hF hfree
  obtain ⟨T, hT, hc, hs⟩ := h F hF (freeOn_compl.mp hfree)
  exact ⟨T, hT, hc, by rw [compl_compl]; exact hs.symm⟩

/-- (5.2, claim (1)) the edge count of `T = ⋃ C_i`: `L` blocks of size `c`, density `p ε`
inside, `2x` between: `L p ε c (c-1) + 2x c² L (L-1) ≤ ε (Lc) (Lc - 1)`. -/
theorem dp_count {c L p x z ε : ℝ} (hc : c = 0 ∨ 1 ≤ c) (hL : 1 ≤ L) (hz1 : z < 1)
    (hz0 : 0 < z) (hpL : p ≤ z * L) (hx : 2 * x ≤ (1 - z) * ε) (hε : 0 ≤ ε) :
    L * p * ε * c * (c - 1) + 2 * x * c ^ 2 * L * (L - 1) ≤ ε * (L * c) * (L * c - 1) := by
  rcases hc with rfl | hc
  · simp
  have hA : 0 ≤ L * ε * c * (c - 1) := by
    have : 0 ≤ c - 1 := by linarith
    have : 0 ≤ L * ε * c := by positivity
    positivity
  have hB : 0 ≤ c ^ 2 * L * (L - 1) := by
    have : 0 ≤ L - 1 := by linarith
    have : 0 ≤ c ^ 2 * L := by positivity
    positivity
  have h1 : L * p * ε * c * (c - 1) ≤ L * (z * L) * ε * c * (c - 1) := by
    have e1 : L * p * ε * c * (c - 1) = p * (L * ε * c * (c - 1)) := by ring
    have e2 : L * (z * L) * ε * c * (c - 1) = (z * L) * (L * ε * c * (c - 1)) := by ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_right hpL hA
  have h2 : 2 * x * c ^ 2 * L * (L - 1) ≤ (1 - z) * ε * c ^ 2 * L * (L - 1) := by
    have e1 : 2 * x * c ^ 2 * L * (L - 1) = 2 * x * (c ^ 2 * L * (L - 1)) := by ring
    have e2 : (1 - z) * ε * c ^ 2 * L * (L - 1) = (1 - z) * ε * (c ^ 2 * L * (L - 1)) := by ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_right hx hB
  have h3 : 0 ≤ ε * L * c * ((c - 1) * (1 - z) + z * (L - 1)) := by
    have : 0 ≤ (c - 1) * (1 - z) + z * (L - 1) := by
      have : 0 ≤ (c - 1) * (1 - z) := mul_nonneg (by linarith) (by linarith)
      have : 0 ≤ z * (L - 1) := mul_nonneg hz0.le (by linarith)
      linarith
    have : 0 ≤ ε * L * c := by positivity
    positivity
  have e : ε * (L * c) * (L * c - 1) - (L * (z * L) * ε * c * (c - 1) +
      (1 - z) * ε * c ^ 2 * L * (L - 1)) = ε * L * c * ((c - 1) * (1 - z) + z * (L - 1)) := by
    ring
  linarith

/-- A union of sets `x`-sparse to `B` is `x`-sparse to `B`. -/
theorem SparseTo.union {G : SimpleGraph V} {x : ℝ} {A A' B : Finset V} (h : SparseTo G x A B)
    (h' : SparseTo G x A' B) : SparseTo G x (A ∪ A') B := fun a ha =>
  (mem_union.mp ha).elim (h a) (h' a)

/-- (5.2, claim (1)) for a blockade in `G`: either a large `Gᶜ`-sparse set, or `T = ⋃ C_i`. -/
theorem dp_core (H : SimpleGraph α) (G : SimpleGraph V) {L : ℕ} {x η p z m ε₁ ε₂ γ : ℝ}
    {F : Finset V} {B : ℕ → Finset V} {w : ℕ} (hF : m ≤ F.card) (hfree : FreeOn H G F)
    (hw : 2 * η * F.card ≤ w) (hB : IsBlockade G x L w B F)
    (hz0 : 0 < z) (hz1 : z < 1) (hp : 1 ≤ p) (hpL : p ≤ z * L) (hx0 : 0 ≤ x)
    (hx1 : 2 * x ≤ (1 - z) * ε₁) (hη : 0 < η) (hγ : 0 ≤ γ)
    (h₁ : DP H G (η * m) (p * ε₁) ε₂ γ) :
    ∃ T ⊆ F, η * γ * F.card ≤ T.card ∧ (Sparse G ε₁ T ∨ Sparse Gᶜ ε₂ T) := by
  set c : ℕ := ⌈η * γ * F.card⌉₊ with hc_def
  have hε₁ : 0 ≤ ε₁ := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  have claim : ∀ k ≤ L, (∃ T ⊆ F, η * γ * F.card ≤ T.card ∧ Sparse Gᶜ ε₂ T) ∨
      ∃ T ⊆ F, T.card = k * c ∧ (∀ i, i + k < L → Disjoint (B i) T ∧ SparseTo G x T (B i)) ∧
        (pairs G T : ℝ) ≤ k * p * ε₁ * c * (c - 1) + 2 * x * c ^ 2 * k * (k - 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      right
      refine ⟨∅, empty_subset _, by simp, fun i _ => ⟨disjoint_empty_right _, ?_⟩, ?_⟩
      · intro a ha; simp at ha
      · simp [pairs]
    | succ k ih =>
      intro hk
      rcases ih (by omega) with hesc | ⟨T, hTF, hTc, hTB, hTp⟩
      · exact Or.inl hesc
      set i := L - (k + 1) with hi_def
      have hik : i + k < L := by omega
      obtain ⟨hdisj, hsp⟩ := hTB i hik
      obtain ⟨hBiF, hBiw⟩ := hB.1 i (by omega)
      have hcr : (cross G (B i) T : ℝ) ≤ x * (B i).card * T.card := by
        rw [cross_comm]
        have := cross_le_of_sparseTo hsp
        linarith
      obtain ⟨B', hB'B, hB'c, hB'sp⟩ := exists_half_sparseTo G hx0 (B i) T hcr
      have hB'η : η * F.card ≤ B'.card := by
        have : (w : ℝ) ≤ (B i).card := by exact_mod_cast hBiw
        linarith
      have hB'm : η * m ≤ B'.card :=
        (mul_le_mul_of_nonneg_left hF hη.le).trans hB'η
      obtain ⟨C, hCB', hCc, hCs⟩ := h₁ B' hB'm (hfree.mono (hB'B.trans hBiF))
      have hCF : C ⊆ F := hCB'.trans (hB'B.trans hBiF)
      have hCη : η * γ * F.card ≤ C.card := by
        have := mul_le_mul_of_nonneg_left hB'η hγ
        linarith
      rcases hCs with hCs | hCs
      swap
      · exact Or.inl ⟨C, hCF, hCη, hCs⟩
      right
      obtain ⟨C', hC'C, hC'c, hC's⟩ :=
        exists_subset_card_eq_sparse hCs (t := c) (Nat.ceil_le.mpr hCη)
      have hC'B : C' ⊆ B i := hC'C.trans (hCB'.trans hB'B)
      have hdCT : Disjoint C' T := disjoint_of_subset_left hC'B hdisj
      refine ⟨C' ∪ T, union_subset (hC'C.trans hCF) hTF, ?_, ?_, ?_⟩
      · rw [card_union_of_disjoint hdCT, hC'c, hTc]; ring
      · intro j hj
        have hji : j < i := by omega
        obtain ⟨hdj, hspj⟩ := hB.2 j i hji (by omega)
        obtain ⟨hdT, hspT⟩ := hTB j (by omega)
        exact ⟨disjoint_union_right.mpr ⟨disjoint_of_subset_right hC'B hdj, hdT⟩,
          (hspj.mono_left hC'B).union hspT⟩
      · rw [pairs_union G hdCT]
        have hcross : (∑ b ∈ T, ((C'.filter (G.Adj b)).card : ℝ)) ≤ 2 * x * c * (k * c) := by
          have h1 : (∑ b ∈ T, ((C'.filter (G.Adj b)).card : ℝ)) = (cross G C' T : ℝ) := by
            rw [cross_comm, cross_eq_sum, Nat.cast_sum]
          have h2 := cross_le_of_sparseTo (hB'sp.mono_left (hC'C.trans hCB'))
          rw [h1]
          rw [hC'c, hTc] at h2
          push_cast at h2
          linarith
        have hC'p : (pairs G C' : ℝ) ≤ p * ε₁ * (c * (c - 1)) := by
          have := hC's; unfold Sparse at this; rw [hC'c] at this; linarith
        push_cast
        nlinarith
  rcases claim L le_rfl with ⟨T, hTF, hTc, hTs⟩ | ⟨T, hTF, hTc, -, hTp⟩
  · exact ⟨T, hTF, hTc, Or.inr hTs⟩
  have hL : (1 : ℝ) ≤ L := by
    rcases Nat.eq_zero_or_pos L with h0 | h0
    · rw [h0, Nat.cast_zero] at hpL; nlinarith
    · exact_mod_cast h0
  refine ⟨T, hTF, ?_, Or.inl ?_⟩
  · rw [hTc, Nat.cast_mul]
    have h1 : η * γ * F.card ≤ c := Nat.le_ceil _
    have h2 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    nlinarith
  · unfold Sparse
    rw [hTc, Nat.cast_mul]
    have hc01 : (c : ℝ) = 0 ∨ 1 ≤ (c : ℝ) := by
      rcases Nat.eq_zero_or_pos c with h | h
      · left; exact_mod_cast h
      · right; exact_mod_cast h
    have := dp_count hc01 hL hz1 hz0 hpL hx1 hε₁
    linarith

/-- (5.2, claim (1)) One step of the density increment. -/
theorem dp_step (H : SimpleGraph α) (G : SimpleGraph V) {L : ℕ} {x η p z m ε₁ ε₂ γ₁ γ₂ : ℝ}
    (hblk : ∀ F : Finset V, m ≤ F.card → FreeOn H G F → ∃ B : ℕ → Finset V, ∃ w : ℕ,
      2 * η * F.card ≤ w ∧ (IsBlockade G x L w B F ∨ IsBlockade Gᶜ x L w B F))
    (hz0 : 0 < z) (hz1 : z < 1) (hp : 1 ≤ p) (hpL : p ≤ z * L) (hx0 : 0 ≤ x)
    (hx1 : 2 * x ≤ (1 - z) * ε₁) (hx2 : 2 * x ≤ (1 - z) * ε₂) (hη : 0 < η)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (h₁ : DP H G (η * m) (p * ε₁) ε₂ γ₁) (h₂ : DP H G (η * m) ε₁ (p * ε₂) γ₂) :
    DP H G m ε₁ ε₂ (η * min γ₁ γ₂) := by
  intro F hF hfree
  obtain ⟨B, w, hw, hB | hB⟩ := hblk F hF hfree
  · obtain ⟨T, hTF, hTc, hTs⟩ :=
      dp_core H G hF hfree hw hB hz0 hz1 hp hpL hx0 hx1 hη hγ₁ h₁
    refine ⟨T, hTF, le_trans ?_ hTc, hTs⟩
    have := mul_le_mul_of_nonneg_left (min_le_left γ₁ γ₂) hη.le
    have h0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
    nlinarith
  · obtain ⟨T, hTF, hTc, hTs⟩ :=
      dp_core Hᶜ Gᶜ hF (freeOn_compl.mpr hfree) hw hB hz0 hz1 hp hpL hx0 hx2 hη hγ₂ h₂.compl
    refine ⟨T, hTF, le_trans ?_ hTc, ?_⟩
    · have := mul_le_mul_of_nonneg_left (min_le_right γ₁ γ₂) hη.le
      have h0 : (0 : ℝ) ≤ F.card := Nat.cast_nonneg _
      nlinarith
    · rw [compl_compl] at hTs; exact hTs.symm

/-- (5.2) `dp_step` iterated `s` times, with blockades available at the thresholds
`η^j m`, `j < s`. -/
theorem dp_iter_aux (H : SimpleGraph α) (G : SimpleGraph V) {L : ℕ} {x η p z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (hp : 1 ≤ p) (hpL : p ≤ z * L) (hx0 : 0 ≤ x) (hη : 0 < η)
    (s : ℕ) : ∀ m ε₁ ε₂ : ℝ, 0 ≤ ε₁ → 0 ≤ ε₂ → 1 ≤ p ^ s * ε₁ * ε₂ →
      2 * x ≤ (1 - z) * ε₁ → 2 * x ≤ (1 - z) * ε₂ →
      (∀ j < s, ∀ F : Finset V, η ^ j * m ≤ F.card → FreeOn H G F →
        ∃ B : ℕ → Finset V, ∃ w : ℕ,
          2 * η * F.card ≤ w ∧ (IsBlockade G x L w B F ∨ IsBlockade Gᶜ x L w B F)) →
      DP H G m ε₁ ε₂ (η ^ s) := by
  induction s with
  | zero =>
    intro m ε₁ ε₂ h1 h2 hpe _ _ _
    rw [pow_zero]
    apply dp_one
    by_contra hcon
    push_neg at hcon
    rw [pow_zero, one_mul] at hpe
    nlinarith
  | succ s ih =>
    intro m ε₁ ε₂ h1 h2 hpe hx1 hx2 hblk
    have hz' : 0 ≤ 1 - z := by linarith
    have hblk' : ∀ j < s, ∀ F : Finset V, η ^ j * (η * m) ≤ F.card → FreeOn H G F →
        ∃ B : ℕ → Finset V, ∃ w : ℕ,
          2 * η * F.card ≤ w ∧ (IsBlockade G x L w B F ∨ IsBlockade Gᶜ x L w B F) :=
      fun j hj F hF hfree => hblk (j + 1) (by omega) F (by rw [pow_succ]; linarith) hfree
    have k1 : DP H G (η * m) (p * ε₁) ε₂ (η ^ s) := by
      refine ih _ _ _ (by positivity) h2 (by rw [pow_succ] at hpe; linarith) ?_ hx2 hblk'
      have : (1 - z) * ε₁ ≤ (1 - z) * (p * ε₁) := by
        apply mul_le_mul_of_nonneg_left _ hz'; nlinarith
      linarith
    have k2 : DP H G (η * m) ε₁ (p * ε₂) (η ^ s) := by
      refine ih _ _ _ h1 (by positivity) (by rw [pow_succ] at hpe; linarith) hx1 ?_ hblk'
      have : (1 - z) * ε₂ ≤ (1 - z) * (p * ε₂) := by
        apply mul_le_mul_of_nonneg_left _ hz'; nlinarith
      linarith
    have hblk0 := hblk 0 (by omega)
    simp only [pow_zero, one_mul] at hblk0
    have := dp_step H G hblk0 hz0 hz1 hp hpL hx0 hx1 hx2 hη (by positivity) (by positivity) k1 k2
    rwa [min_self, ← pow_succ'] at this

/-- (5.2) Iterating `dp_step` `t` times. -/
theorem dp_iter (H : SimpleGraph α) (G : SimpleGraph V) {L t : ℕ} {x η p z n ε : ℝ}
    (hblk : ∀ F : Finset V, η ^ t * n ≤ F.card → FreeOn H G F → ∃ B : ℕ → Finset V, ∃ w : ℕ,
      2 * η * F.card ≤ w ∧ (IsBlockade G x L w B F ∨ IsBlockade Gᶜ x L w B F))
    (hz0 : 0 < z) (hz1 : z < 1) (hp : 1 ≤ p) (hpL : p ≤ z * L) (hx0 : 0 ≤ x)
    (hx : 2 * x ≤ (1 - z) * ε) (hη : 0 < η) (hη1 : η ≤ 1) (hn : 0 ≤ n)
    (hpt : 1 ≤ p ^ t * ε ^ 2) :
    DP H G n ε ε (η ^ t) := by
  have hε : 0 ≤ ε := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  refine dp_iter_aux H G hz0 hz1 hp hpL hx0 hη t n ε ε hε hε (by nlinarith) hx hx
    fun j hj F hF hfree => hblk F ?_ hfree
  have : η ^ t ≤ η ^ j := pow_le_pow_of_le_one hη.le hη1 hj.le
  nlinarith

/-- `y / 2 ≤ ⌊y⌋₊` for `y ≥ 1`. -/
theorem half_le_floor {y : ℝ} (hy : 1 ≤ y) : y / 2 ≤ ⌊y⌋₊ := by
  have h1 : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hy
  have h2 := Nat.lt_floor_add_one y
  linarith

/-- (5.2) with the parameters `z = 1/2`, `x = ε/4`, `L = ⌈log (4/ε)⌉₊`, `p = L/2`,
`η = x^d/4`. -/
theorem exists_sparse_of_freeOn_comb {α : Type u} [Fintype α] [DecidableEq α] (H : SimpleGraph α) {d : ℕ}
    (hd : Divisive H d) {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (hG : FreeOn H G univ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / (2 * Fintype.card α))
    (hL : 2 ≤ Real.log (4 / ε)) (t : ℕ) (ht : 1 ≤ ((⌈Real.log (4 / ε)⌉₊ : ℝ) / 2) ^ t * ε ^ 2) :
    ∃ T : Finset W, (ε / 4) ^ d * ((ε / 4) ^ d / 4) ^ t / 2 * Fintype.card W ≤ T.card ∧
      (Sparse G ε T ∨ Sparse Gᶜ ε T) := by
  set x : ℝ := ε / 4 with hx_def
  set η : ℝ := x ^ d / 4 with hη_def
  set L₀ : ℕ := ⌈Real.log (4 / ε)⌉₊ with hL₀
  have hk : 1 ≤ Fintype.card α := by
    rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
    · rw [h, Nat.cast_zero, mul_zero, div_zero] at hε; linarith
    · exact h
  have hkR : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast hk
  have hε1 : ε ≤ 1 / 2 := hε.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by linarith
  have hx8 : x ≤ 1 / (8 * Fintype.card α) := by
    have : 1 / (8 * (Fintype.card α : ℝ)) = 1 / (2 * Fintype.card α) / 4 := by
      field_simp; ring
    rw [this]; linarith
  have hxd1 : x ^ d ≤ 1 := pow_le_one₀ hx0.le hx1
  have hxd0 : 0 < x ^ d := by positivity
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by linarith
  have hn : (0 : ℝ) ≤ Fintype.card W := Nat.cast_nonneg _
  have hηt : 0 ≤ η ^ t := by positivity
  by_cases hbig : 1 ≤ x ^ d * η ^ t * Fintype.card W
  · have hblk : ∀ F : Finset W, η ^ t * (Fintype.card W : ℝ) ≤ F.card → FreeOn H G F →
        ∃ B : ℕ → Finset W, ∃ w : ℕ,
          2 * η * F.card ≤ w ∧ (IsBlockade G x L₀ w B F ∨ IsBlockade Gᶜ x L₀ w B F) := by
      intro F hF hfree
      have hy : 1 ≤ x ^ d * F.card := by
        have := mul_le_mul_of_nonneg_left hF hxd0.le
        linarith
      have hFne : F.Nonempty := by
        rw [← card_pos]
        by_contra h0
        push_neg at h0
        have : F.card = 0 := by omega
        rw [this, Nat.cast_zero, mul_zero] at hy
        linarith
      obtain ⟨L, hLl, B, hB⟩ := hd G F x hx0 hx8 hFne hfree
      have hLL : L₀ ≤ L := Nat.ceil_le.mpr (by
        have : 1 / x = 4 / ε := by rw [hx_def]; field_simp
        rw [← this]; exact hLl)
      refine ⟨B, _, ?_, hB.imp (fun h => h.take hLL) (fun h => h.take hLL)⟩
      have := half_le_floor hy
      rw [hη_def]; linarith
    have hL₀ : (2 : ℝ) ≤ L₀ := hL.trans (Nat.le_ceil _)
    have hdp := dp_iter H G (L := L₀) (z := 1 / 2) (p := (L₀ : ℝ) / 2) hblk (by norm_num)
      (by norm_num) (by linarith) (by linarith) hx0.le (by rw [hx_def]; linarith) hη0 hη1 hn ht
    obtain ⟨T, -, hTc, hTs⟩ := hdp univ (by rw [card_univ]) hG
    refine ⟨T, ?_, hTs⟩
    rw [card_univ] at hTc
    have : x ^ d * η ^ t / 2 * Fintype.card W ≤ η ^ t * Fintype.card W := by
      have := mul_nonneg hηt hn
      nlinarith
    linarith
  · push_neg at hbig
    rcases isEmpty_or_nonempty W with hW | ⟨⟨v⟩⟩
    · refine ⟨∅, by simp, Or.inl (sparse_of_card_le_one (by simp))⟩
    · refine ⟨{v}, ?_, Or.inl (sparse_of_card_le_one (by simp))⟩
      rw [card_singleton, Nat.cast_one]
      have : x ^ d * η ^ t / 2 * Fintype.card W = x ^ d * η ^ t * Fintype.card W / 2 := by ring
      rw [this]; linarith

end Increment

/-- `x ^ d * (x ^ d / 4) ^ t / 2 ≥ x ^ ((d + 1) * (t + 1))` for `0 < x ≤ 1/4`. -/
lemma pow_bound_aux {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 4) (d t : ℕ) :
    x ^ ((d + 1) * (t + 1)) ≤ x ^ d * (x ^ d / 4) ^ t / 2 := by
  have h1 : x ^ ((d + 1) * (t + 1)) = x ^ d * (x ^ d * x) ^ t * x := by
    ring
  rw [h1]
  have hxd : 0 ≤ x ^ d := by positivity
  have h2 : (x ^ d * x) ^ t ≤ (x ^ d / 4) ^ t :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) t
  have h3 : 0 ≤ (x ^ d * x) ^ t := by positivity
  calc x ^ d * (x ^ d * x) ^ t * x ≤ x ^ d * (x ^ d / 4) ^ t * (1 / 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h2 hxd) (by linarith) hx0.le
        positivity
    _ = x ^ d * (x ^ d / 4) ^ t / 2 := by ring

/-- (5.2, analytic part) The `δ` of `exists_sparse_of_freeOn_comb` is at least `exp (-C log² (1/ε) / log log (1/ε))`
for a suitable `t`. -/
theorem loglog_density_bound (k d : ℕ) (hk : 1 ≤ k) : ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ε ≤ 1 / (2 * k) ∧ 2 ≤ Real.log (4 / ε) ∧ ∃ t : ℕ,
      1 ≤ ((⌈Real.log (4 / ε)⌉₊ : ℝ) / 2) ^ t * ε ^ 2 ∧
      exp (-(C * Real.log (1 / ε) ^ 2 / Real.log (Real.log (1 / ε)))) ≤
        (ε / 4) ^ d * ((ε / 4) ^ d / 4) ^ t / 2 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨12 * (d + 1), min (1 / (2 * k)) (exp (-4)), by positivity,
    lt_min (by positivity) (exp_pos _), fun ε hε0 hε => ?_⟩
  have hε1 : ε < 1 / (2 * k) := hε.trans_le (min_le_left _ _)
  have hε2 : ε < exp (-4) := hε.trans_le (min_le_right _ _)
  set u := Real.log (1 / ε) with hu
  have hεu : ε = exp (-u) := by
    rw [hu, one_div, Real.log_inv, neg_neg, exp_log hε0]
  have hu4 : 4 < u := by
    have : Real.log ε < -4 := by
      rw [← Real.log_exp (-4)]; exact Real.log_lt_log hε0 hε2
    rw [hu, one_div, Real.log_inv]; linarith
  have hlog4 : Real.log 4 < 2 := by
    have := Real.log_two_lt_d9
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlog4' : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have h4e : Real.log (4 / ε) = Real.log 4 + u := by
    rw [hu, div_eq_mul_one_div 4 ε, Real.log_mul (by norm_num) (by positivity)]
  refine ⟨hε1.le, by rw [h4e]; linarith, ?_⟩
  -- `log (u/2) ≥ log u / 2 > 0`
  have hu0 : 0 < u := by linarith
  have hlu : Real.log 4 < Real.log u := Real.log_lt_log (by norm_num) hu4
  have hlu2 : Real.log (u / 2) = Real.log u - Real.log 2 := Real.log_div hu0.ne' (by norm_num)
  have h42 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlu2' : Real.log u / 2 ≤ Real.log (u / 2) := by rw [hlu2]; linarith
  have hlu0 : 0 < Real.log u := by linarith
  have hlh0 : 0 < Real.log (u / 2) := by linarith
  have hlu_le : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu0).trans (by linarith)
  set t : ℕ := ⌈2 * u / Real.log (u / 2)⌉₊ with ht
  refine ⟨t, ?_, ?_⟩
  · -- `(L/2)^t ≥ (u/2)^t ≥ exp (2u) = ε⁻²`
    have hL : u ≤ (⌈Real.log (4 / ε)⌉₊ : ℝ) := by
      rw [h4e]; exact (by linarith : u ≤ Real.log 4 + u).trans (Nat.le_ceil _)
    have h1 : (u / 2) ^ t ≤ ((⌈Real.log (4 / ε)⌉₊ : ℝ) / 2) ^ t :=
      pow_le_pow_left₀ (by positivity) (by linarith) t
    have h2 : (u / 2) ^ t = exp (t * Real.log (u / 2)) := by
      rw [Real.exp_nat_mul, exp_log (by positivity)]
    have h3 : 2 * u ≤ t * Real.log (u / 2) := by
      have := Nat.le_ceil (2 * u / Real.log (u / 2))
      rw [← ht] at this
      rwa [div_le_iff₀ hlh0] at this
    have h4 : exp (2 * u) * ε ^ 2 = 1 := by
      rw [hεu, ← Real.exp_nat_mul, ← Real.exp_add]; simp
    calc (1 : ℝ) = exp (2 * u) * ε ^ 2 := h4.symm
      _ ≤ (u / 2) ^ t * ε ^ 2 := by
        rw [h2]; gcongr
      _ ≤ _ := by gcongr
  · have hx0 : 0 < ε / 4 := by positivity
    have hx : ε / 4 ≤ 1 / 4 := by
      have : ε < 1 := hε2.trans (by rw [Real.exp_lt_one_iff]; norm_num)
      linarith
    refine le_trans ?_ (pow_bound_aux hx0 hx d t)
    -- `(ε/4)^m = exp (-m (u + log 4))`
    have hm : (ε / 4) ^ ((d + 1) * (t + 1)) =
        exp (-(((d + 1) * (t + 1) : ℕ) * (u + Real.log 4))) := by
      rw [show -(((d + 1) * (t + 1) : ℕ) * (u + Real.log 4)) =
          ((d + 1) * (t + 1) : ℕ) * Real.log (ε / 4) by
        rw [Real.log_div hε0.ne' (by norm_num), hεu, Real.log_exp]; ring]
      rw [Real.exp_nat_mul, exp_log hx0]
    rw [hm, exp_le_exp, neg_le_neg_iff]
    -- `t + 1 ≤ 6 u / log u`
    have ht1 : (t : ℝ) + 1 ≤ 6 * u / Real.log u := by
      have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * u / Real.log (u / 2))
      rw [← ht] at hc
      have ha : 2 * u / Real.log (u / 2) ≤ 4 * u / Real.log u := by
        rw [div_le_div_iff₀ hlh0 hlu0]; nlinarith
      have hb : 2 ≤ 2 * u / Real.log u := by
        rw [le_div_iff₀ hlu0]; linarith
      have : 6 * u / Real.log u = 4 * u / Real.log u + 2 * u / Real.log u := by ring
      linarith
    have hcast : (((d + 1) * (t + 1) : ℕ) : ℝ) = ((d : ℝ) + 1) * ((t : ℝ) + 1) := by push_cast; ring
    rw [hcast]
    have hd0 : (0 : ℝ) ≤ d + 1 := by positivity
    calc ((d : ℝ) + 1) * ((t : ℝ) + 1) * (u + Real.log 4)
        ≤ ((d : ℝ) + 1) * (6 * u / Real.log u) * (2 * u) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left ht1 hd0) (by linarith) (by positivity)
          positivity
      _ = 12 * ((d : ℝ) + 1) * u ^ 2 / Real.log u := by ring

/-- Density theorem for induced-`H`-free graphs (BNSS 5.2, "a loglog step towards
Erdős–Hajnal"): an induced-`H`-free graph on `n` vertices has a set of size
`≥ exp(-C log²(1/ε) / log log(1/ε)) n` with edge density `≤ ε` in `G` or in `Gᶜ`, for all small
`ε > 0`. With `exists_indep_min_of_sparse` this gives homogeneous sets of size
`exp(c √(log n log log n))`. -/
theorem exists_sparse_of_freeOn_loglog {α : Type u} [Fintype α] [DecidableEq α] (H : SimpleGraph α) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
      (ε : ℝ), 0 < ε → ε < ε₀ → FreeOn H G univ →
      ∃ T : Finset W,
        exp (-(C * Real.log (1 / ε) ^ 2 / Real.log (Real.log (1 / ε)))) * Fintype.card W ≤
          T.card ∧ (Sparse G ε T ∨ Sparse Gᶜ ε T) := by
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hk | hk
  · -- `H` is empty: no graph is `H`-free
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hk
    refine ⟨1, 1, one_pos, one_pos, fun G ε _ _ hG => absurd ?_ hG⟩
    exact ⟨Function.Embedding.ofIsEmpty, fun a => isEmptyElim a, by ext a; exact isEmptyElim a⟩
  obtain ⟨d, -, hd⟩ := exists_divisive H
  obtain ⟨C, ε₀, hC, hε₀, h⟩ := loglog_density_bound (Fintype.card α) d hk
  refine ⟨C, ε₀, hC, hε₀, fun G ε hε0 hε hG => ?_⟩
  obtain ⟨h1, h2, t, ht, hδ⟩ := h ε hε0 hε
  obtain ⟨T, hT, hs⟩ := exists_sparse_of_freeOn_comb H hd G hG hε0 h1 h2 t ht
  exact ⟨T, (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)).trans hT, hs⟩

end Erdos61P5
