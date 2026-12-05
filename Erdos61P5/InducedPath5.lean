module

public import Mathlib
public import Erdos61P5.InducedDensity

@[expose] public section

open SimpleGraph Finset Real Filter
open scoped Classical

namespace Erdos61P5.Path5

variable {V : Type} [Fintype V] [DecidableEq V]
/-! ### Section 1: definitions, Rödl, 4.1, 4.2, 4.4 -/

/-- The house: the complement of the path on five vertices. -/
abbrev house : SimpleGraph (Fin 5) := (pathGraph 5)ᶜ

/-- Every vertex of `S` has at most `ε |S|` neighbours in `S` (paper: `G[S]` is `ε`-sparse). -/
def MaxSparse (G : SimpleGraph V) (ε : ℝ) (S : Finset V) : Prop :=
  ∀ v ∈ S, ((S.filter (G.Adj v)).card : ℝ) ≤ ε * S.card

/-- `G[S]` or its complement is `ε`-sparse. -/
def Restricted (G : SimpleGraph V) (ε : ℝ) (S : Finset V) : Prop :=
  MaxSparse G ε S ∨ MaxSparse Gᶜ ε S

/-- Every vertex of `A` is adjacent to every vertex of `B`. -/
def Complete (G : SimpleGraph V) (A B : Finset V) : Prop := ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

/-- No edges between `A` and `B`. -/
def Anticomplete (G : SimpleGraph V) (A B : Finset V) : Prop := ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

/-- A `(k, w)`-blockade in `S`: disjoint blocks `B 0, …, B (k-1)` inside `S` of size `≥ w`. -/
structure IsBlk (B : ℕ → Finset V) (k : ℕ) (w : ℝ) (S : Finset V) : Prop where
  sub : ∀ i < k, B i ⊆ S
  disj : ∀ i < k, ∀ j < k, i ≠ j → Disjoint (B i) (B j)
  card : ∀ i < k, w ≤ ((B i).card : ℝ)

/-- Each pair of blocks is complete or anticomplete. -/
def PureBlk (G : SimpleGraph V) (B : ℕ → Finset V) (k : ℕ) : Prop :=
  ∀ i < k, ∀ j < k, i ≠ j → Complete G (B i) (B j) ∨ Anticomplete G (B i) (B j)

/-- All pairs of blocks complete. -/
def CompleteBlk (G : SimpleGraph V) (B : ℕ → Finset V) (k : ℕ) : Prop :=
  ∀ i < k, ∀ j < k, i ≠ j → Complete G (B i) (B j)

/-- All pairs of blocks anticomplete. -/
def AntiBlk (G : SimpleGraph V) (B : ℕ → Finset V) (k : ℕ) : Prop :=
  ∀ i < k, ∀ j < k, i ≠ j → Anticomplete G (B i) (B j)

/-- Later blocks are `x`-sparse to earlier ones (paper: an `x`-sparse blockade). -/
def SparseBlk (G : SimpleGraph V) (x : ℝ) (B : ℕ → Finset V) (k : ℕ) : Prop :=
  ∀ i < k, ∀ j < k, i < j → SparseTo G x (B j) (B i)

/-- Each pair of blocks is complete or weakly `x`-sparse (edge density `≤ x`). -/
def CoWBlk (G : SimpleGraph V) (x : ℝ) (B : ℕ → Finset V) (k : ℕ) : Prop :=
  ∀ i < k, ∀ j < k, i ≠ j →
    Complete G (B i) (B j) ∨ (cross G (B i) (B j) : ℝ) ≤ x * (B i).card * (B j).card

/-- Markov on degrees inside one set: a set `T` of edge density `≤ c` has a subset of at least
half its size in which every vertex has at most `4c` times its size neighbours. To pass from
density-sparse (`Sparse`) to max-degree-sparse (`MaxSparse`). -/
theorem exists_maxSparse_of_sparse (G : SimpleGraph V) {c : ℝ} (hc : 0 ≤ c) (T : Finset V)
    (h : Sparse G c T) : ∃ T' ⊆ T, (T.card : ℝ) ≤ 2 * T'.card ∧ MaxSparse G (4 * c) T' := by
  have hx : (cross G T T : ℝ) ≤ c * T.card * T.card := by
    have he : cross G T T = pairs G T := rfl
    rw [he]
    unfold Sparse at h
    have h0 : (0:ℝ) ≤ T.card := by positivity
    nlinarith [mul_nonneg hc h0]
  obtain ⟨T', hT', hcard, hsp⟩ := exists_half_sparseTo G hc T T hx
  refine ⟨T', hT', hcard, fun v hv => ?_⟩
  have h1 := hsp v hv
  have h2 : ((T'.filter (G.Adj v)).card : ℝ) ≤ (T.filter (G.Adj v)).card := by
    exact_mod_cast card_le_card (filter_subset_filter _ hT')
  nlinarith [mul_le_mul_of_nonneg_left hcard hc]

/-- Rödl's theorem (max-degree form), from the memo's BNSS density theorem. -/
theorem rodl {α : Type} [Fintype α] [DecidableEq α] (H : SimpleGraph α) (ε : ℝ)
    (hε : 0 < ε) (hε2 : ε < 1 / 2) : ∃ δ > (0 : ℝ), ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) (S : Finset V), FreeOn H G S →
      ∃ T ⊆ S, δ * S.card ≤ T.card ∧ Restricted G ε T := by
  by_cases hα : 2 ≤ Fintype.card α
  · have hε' : 0 < ε / 4 := by positivity
    obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 / (ε / 4) < (3 / 2 : ℝ) ^ N :=
      pow_unbounded_of_one_lt _ (by norm_num)
    have hN' : 1 ≤ (3 / 2 : ℝ) ^ N * (ε / 4) := by
      rw [div_lt_iff₀ hε'] at hN; linarith
    refine ⟨((ε / 4 / 4) ^ Fintype.card α / (Fintype.card α : ℝ)) ^ (2 * N) / 2,
      by positivity, ?_⟩
    intro V _ _ G S hS
    have h4 : 4 * (ε / 4) = ε := by ring
    obtain ⟨T, hTS, hTc, hsp⟩ := densityProp_eps (V := V) hα hε' (by linarith) N hN' H G S hS
    rcases hsp with hsp | hsp
    · obtain ⟨T', hT', h1, h2⟩ := exists_maxSparse_of_sparse G hε'.le T hsp
      refine ⟨T', hT'.trans hTS, by linarith, Or.inl ?_⟩
      rwa [h4] at h2
    · obtain ⟨T', hT', h1, h2⟩ := exists_maxSparse_of_sparse Gᶜ hε'.le T hsp
      refine ⟨T', hT'.trans hTS, by linarith, Or.inr ?_⟩
      rwa [h4] at h2
  · refine ⟨1, one_pos, ?_⟩
    intro V _ _ G S hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨∅, subset_refl _, by simp, Or.inl (by simp [MaxSparse])⟩
    · exfalso
      apply hS
      haveI : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      refine ⟨⟨fun _ => v, fun a b _ => Subsingleton.elim a b⟩, fun _ => hv, ?_⟩
      ext a b
      obtain rfl := Subsingleton.elim a b
      simp

/-- A walk in `G[F]` from inside `X` to outside `X` crosses an edge of `G` from `X ∩ F` to
`F ∖ X`. To find an edge leaving a set along a path inside `F`. -/
theorem exists_adj_cross_of_reachable (G : SimpleGraph V) (F X : Finset V) {a b : V}
    (ha : a ∈ F) (hb : b ∈ F) (h : (G.induce (F : Set V)).Reachable ⟨a, ha⟩ ⟨b, hb⟩)
    (haX : a ∈ X) (hbX : b ∉ X) : ∃ c ∈ F, c ∈ X ∧ ∃ d ∈ F, d ∉ X ∧ G.Adj c d := by
  obtain ⟨p⟩ := h
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {x | x.1 ∈ X} haX hbX
  refine ⟨d.toProd.1.1, d.toProd.1.2, hd1, d.toProd.2.1, d.toProd.2.2, hd2, ?_⟩
  have := d.adj
  simpa using this

/-- Cut criterion for connectivity of an induced subgraph: `G[T]` is connected iff `T` is
nonempty and every nonempty proper part `X` of `T` has an edge of `G` to `T ∖ X`. To use or
prove connectivity of `G.induce T` without walks. -/
theorem connected_induce_iff_cut (G : SimpleGraph V) (T : Finset V) :
    (G.induce (T : Set V)).Connected ↔ T.Nonempty ∧
      ∀ X ⊆ T, X.Nonempty → (T \ X).Nonempty → ∃ a ∈ X, ∃ b ∈ T, b ∉ X ∧ G.Adj a b := by
  constructor
  · intro hc
    refine ⟨?_, ?_⟩
    · obtain ⟨⟨v, hv⟩⟩ := hc.nonempty
      exact ⟨v, hv⟩
    · rintro X hXT ⟨a, ha⟩ ⟨b, hb⟩
      rw [Finset.mem_sdiff] at hb
      obtain ⟨c, -, hcX, d, hdT, hdX, hcd⟩ :=
        exists_adj_cross_of_reachable G T X (hXT ha) hb.1 (hc.preconnected _ _) ha hb.2
      exact ⟨c, hcX, d, hdT, hdX, hcd⟩
  · rintro ⟨⟨t, ht⟩, hcut⟩
    rw [connected_iff_exists_forall_reachable]
    refine ⟨⟨t, ht⟩, ?_⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨⟨w, hw⟩, hwr⟩ := hcon
    obtain ⟨a, haX, b, hbT, hbX, hab⟩ := hcut
      (T.filter (fun b => ∃ hb : b ∈ T,
        (G.induce (T : Set V)).Reachable ⟨t, ht⟩ ⟨b, hb⟩)) (filter_subset _ _)
      ⟨t, mem_filter.mpr ⟨ht, ht, Reachable.refl _⟩⟩
      ⟨w, Finset.mem_sdiff.mpr ⟨hw, fun h => hwr (mem_filter.mp h).2.2⟩⟩
    apply hbX
    obtain ⟨haT, ha', hreach⟩ := mem_filter.mp haX
    refine mem_filter.mpr ⟨hbT, hbT, hreach.trans ?_⟩
    apply SimpleGraph.Adj.reachable
    simpa using hab

/-- The component of a connected `T ⊆ F` in `G[F]`: a connected `J` with `T ⊆ J ⊆ F` and no
edge of `G` from `J` to `F ∖ J`. To pass from a connected set to the whole component. -/
theorem exists_component (G : SimpleGraph V) (F T : Finset V) (hTF : T ⊆ F)
    (hT : (G.induce (T : Set V)).Connected) :
    ∃ J, T ⊆ J ∧ J ⊆ F ∧ (G.induce (J : Set V)).Connected ∧
      ∀ a ∈ J, ∀ b ∈ F, G.Adj a b → b ∈ J := by
  rw [connected_induce_iff_cut] at hT
  obtain ⟨⟨t, ht⟩, hcutT⟩ := hT
  have htF := hTF ht
  set J := F.filter (fun b => ∃ hb : b ∈ F,
    (G.induce (F : Set V)).Reachable ⟨t, htF⟩ ⟨b, hb⟩) with hJ
  have hclosed : ∀ a ∈ J, ∀ b ∈ F, G.Adj a b → b ∈ J := by
    intro a ha b hb hab
    obtain ⟨haF, ha', hreach⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨hb, hb, hreach.trans ?_⟩
    apply SimpleGraph.Adj.reachable
    simpa using hab
  have htJ : t ∈ J := mem_filter.mpr ⟨htF, htF, Reachable.refl _⟩
  refine ⟨J, ?_, filter_subset _ _, ?_, hclosed⟩
  · intro x hx
    by_contra hxJ
    obtain ⟨a, haX, b, hbT, hbX, hab⟩ := hcutT (T.filter (· ∈ J)) (filter_subset _ _)
      ⟨t, mem_filter.mpr ⟨ht, htJ⟩⟩ ⟨x, Finset.mem_sdiff.mpr ⟨hx, fun h => hxJ (mem_filter.mp h).2⟩⟩
    exact hbX (mem_filter.mpr ⟨hbT, hclosed a (mem_filter.mp haX).2 b (hTF hbT) hab⟩)
  · rw [connected_induce_iff_cut]
    refine ⟨⟨t, htJ⟩, ?_⟩
    rintro X hXJ ⟨a, ha⟩ ⟨b, hb⟩
    rw [Finset.mem_sdiff] at hb
    obtain ⟨_, haF, hra⟩ := mem_filter.mp (hXJ ha)
    obtain ⟨_, hbF, hrb⟩ := mem_filter.mp hb.1
    obtain ⟨c, hcF, hcX, d, hdF, hdX, hcd⟩ :=
      exists_adj_cross_of_reachable G F X haF hbF (hra.symm.trans hrb) ha hb.2
    exact ⟨c, hcX, d, hclosed c (hXJ hcX) d hdF hcd, hdX, hcd⟩

/-- A single vertex induces a connected graph. -/
theorem connected_induce_singleton (G : SimpleGraph V) (v : V) :
    (G.induce (({v} : Finset V) : Set V)).Connected := by
  rw [connected_induce_iff_cut]
  refine ⟨singleton_nonempty v, ?_⟩
  rintro X hX ⟨a, ha⟩ ⟨b, hb⟩
  have ha' := mem_singleton.mp (hX ha)
  have hb' := Finset.mem_sdiff.mp hb
  rw [mem_singleton.mp hb'.1, ← ha'] at hb'
  exact absurd ha hb'.2

/-- Bin extraction for closed sets: inside `S' ⊆ S` closed under `K`-edges (in `S`), if every
connected set has fewer than `m` vertices and `w ≤ |S'|`, some union `b ⊆ S'` of components
has `w ≤ |b| < w + m`. To group small components into blocks of a given size. -/
theorem exists_closed_bin (K : SimpleGraph V) (S S' : Finset V) (hS' : S' ⊆ S)
    (hcl : ∀ a ∈ S', ∀ c ∈ S, K.Adj a c → c ∈ S') {m w : ℝ}
    (hsmall : ∀ J ⊆ S, J.Nonempty → (K.induce (J : Set V)).Connected → (J.card : ℝ) < m)
    (hw : 0 < w) (hwS : w ≤ S'.card) :
    ∃ b ⊆ S', (∀ a ∈ b, ∀ c ∈ S, K.Adj a c → c ∈ b) ∧ w ≤ b.card ∧ (b.card : ℝ) < w + m := by
  set cands := S'.powerset.filter
    (fun b => (∀ a ∈ b, ∀ c ∈ S, K.Adj a c → c ∈ b) ∧ (b.card : ℝ) < w) with hcands
  have hempty : (∅ : Finset V) ∈ cands := by simp [hcands, hw]
  obtain ⟨b, hb, hmax⟩ := exists_max_image cands card ⟨∅, hempty⟩
  obtain ⟨hbS', hbcl, hbw⟩ : b ⊆ S' ∧ (∀ a ∈ b, ∀ c ∈ S, K.Adj a c → c ∈ b) ∧
      (b.card : ℝ) < w := by
    simp only [hcands, mem_filter, mem_powerset] at hb
    exact ⟨hb.1, hb.2.1, hb.2.2⟩
  obtain ⟨v, hv⟩ : (S' \ b).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have : S' ⊆ b := by rwa [sdiff_eq_empty_iff_subset] at h
    have := card_le_card this
    have : (S'.card : ℝ) ≤ b.card := by exact_mod_cast this
    linarith
  obtain ⟨hvS', hvb⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨J, hvJ, hJS', hJc, hJcl⟩ :=
    exists_component K S' {v} (singleton_subset_iff.mpr hvS') (connected_induce_singleton K v)
  have hvJ' : v ∈ J := hvJ (mem_singleton_self v)
  have hJclS : ∀ a ∈ J, ∀ c ∈ S, K.Adj a c → c ∈ J := fun a ha c hc hac =>
    hJcl a ha c (hcl a (hJS' ha) c hc hac) hac
  have hJm := hsmall J (hJS'.trans hS') ⟨v, hvJ'⟩ hJc
  have hdisj : Disjoint J b := by
    rw [Finset.disjoint_left]
    intro a haJ hab
    have hc := (connected_induce_iff_cut K J).mp hJc
    obtain ⟨x, hxX, y, hyJ, hyX, hxy⟩ := hc.2 (J.filter (· ∈ b)) (filter_subset _ _)
      ⟨a, mem_filter.mpr ⟨haJ, hab⟩⟩
      ⟨v, Finset.mem_sdiff.mpr ⟨hvJ', fun h => hvb (mem_filter.mp h).2⟩⟩
    exact hyX (mem_filter.mpr ⟨hyJ, hbcl x (mem_filter.mp hxX).2 y (hS' (hJS' hyJ)) hxy⟩)
  have hcard : (b ∪ J).card = b.card + J.card := card_union_of_disjoint hdisj.symm
  have hJpos : 0 < J.card := card_pos.mpr ⟨v, hvJ'⟩
  have hbJcl : ∀ a ∈ b ∪ J, ∀ c ∈ S, K.Adj a c → c ∈ b ∪ J := by
    intro a ha c hc hac
    rcases mem_union.mp ha with ha | ha
    · exact mem_union_left _ (hbcl a ha c hc hac)
    · exact mem_union_right _ (hJclS a ha c hc hac)
  refine ⟨b ∪ J, union_subset hbS' hJS', hbJcl, ?_, ?_⟩
  · by_contra hlt
    push_neg at hlt
    have hmem : b ∪ J ∈ cands := by
      simp only [hcands, mem_filter, mem_powerset]
      exact ⟨union_subset hbS' hJS', hbJcl, hlt⟩
    have := hmax _ hmem
    omega
  · rw [hcard]; push_cast; linarith

/-- Iterated bin extraction: `j + 1` disjoint closed blocks of size `≥ w` inside a closed `S'`
with `w + j (w + m) ≤ |S'|`, when every connected set has fewer than `m` vertices. -/
theorem exists_closed_blocks (K : SimpleGraph V) (S : Finset V) {m w : ℝ}
    (hsmall : ∀ J ⊆ S, J.Nonempty → (K.induce (J : Set V)).Connected → (J.card : ℝ) < m)
    (hw : 0 < w) (hm : 0 < m) (j : ℕ) :
    ∀ S' ⊆ S, (∀ a ∈ S', ∀ c ∈ S, K.Adj a c → c ∈ S') → w + j * (w + m) ≤ S'.card →
    ∃ B : ℕ → Finset V, (∀ i ≤ j, B i ⊆ S' ∧ (∀ a ∈ B i, ∀ c ∈ S, K.Adj a c → c ∈ B i) ∧
      w ≤ (B i).card) ∧ ∀ i ≤ j, ∀ i' ≤ j, i ≠ i' → Disjoint (B i) (B i') := by
  induction j with
  | zero =>
    intro S' _ hcl hcard
    refine ⟨fun _ => S', fun i _ => ⟨subset_refl _, hcl, by simpa using hcard⟩, ?_⟩
    intro i hi i' hi' hne
    omega
  | succ j ih =>
    intro S' hS' hcl hcard
    have hwS : w ≤ S'.card := by
      have : (0:ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (w + m) := by positivity
      linarith
    obtain ⟨b, hbS', hbcl, hbw, hbm⟩ := exists_closed_bin K S S' hS' hcl hsmall hw hwS
    have hcl'' : ∀ a ∈ S' \ b, ∀ c ∈ S, K.Adj a c → c ∈ S' \ b := by
      intro a ha c hc hac
      obtain ⟨haS', hab⟩ := Finset.mem_sdiff.mp ha
      refine Finset.mem_sdiff.mpr ⟨hcl a haS' c hc hac, fun hcb => hab ?_⟩
      exact hbcl c hcb a (hS' haS') hac.symm
    have hcard'' : w + j * (w + m) ≤ (S' \ b).card := by
      rw [card_sdiff_of_subset hbS']
      have : (b.card : ℝ) ≤ S'.card := by exact_mod_cast card_le_card hbS'
      rw [Nat.cast_sub (card_le_card hbS')]
      push_cast at hcard
      linarith
    obtain ⟨B', hB', hB'd⟩ := ih (S' \ b) (sdiff_subset.trans hS') hcl'' hcard''
    refine ⟨fun i => if i = 0 then b else B' (i - 1), ?_, ?_⟩
    · intro i hi
      by_cases h0 : i = 0
      · simp only [h0, if_true]; exact ⟨hbS', hbcl, hbw⟩
      · simp only [h0, if_false]
        obtain ⟨h1, h2, h3⟩ := hB' (i - 1) (by omega)
        exact ⟨h1.trans sdiff_subset, h2, h3⟩
    · have hdb : ∀ i ≤ j, Disjoint b (B' i) := fun i hi =>
        Finset.disjoint_of_subset_right (hB' i hi).1 disjoint_sdiff
      intro i hi i' hi' hne
      by_cases h0 : i = 0 <;> by_cases h0' : i' = 0
      · omega
      · simp only [h0, h0', if_true, if_false]; exact hdb _ (by omega)
      · simp only [h0, h0', if_true, if_false]; exact (hdb _ (by omega)).symm
      · simp only [h0, h0', if_false]; exact hB'd _ (by omega) _ (by omega) (by omega)

/-- (4.1) No large anticonnected set (`Gᶜ[T]` connected) ⇒ a complete `(k, |S|/k²)`-blockade. -/
theorem lemma41 (G : SimpleGraph V) (S : Finset V) (k : ℕ) (hk : 2 ≤ k) :
    (∃ T ⊆ S, T.Nonempty ∧ (S.card : ℝ) ≤ k * T.card ∧ (Gᶜ.induce (T : Set V)).Connected) ∨
    ∃ B : ℕ → Finset V, IsBlk B k (S.card / (k : ℝ) ^ 2) S ∧ CompleteBlk G B k := by
  by_cases h : ∃ T ⊆ S, T.Nonempty ∧ (S.card : ℝ) ≤ k * T.card ∧
      (Gᶜ.induce (T : Set V)).Connected
  · exact Or.inl h
  right
  push_neg at h
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
  · refine ⟨fun _ => ∅, ⟨fun _ _ => empty_subset _, fun _ _ _ _ _ => disjoint_empty_left _,
      fun _ _ => by simp [hS0]⟩, fun _ _ _ _ _ a ha => absurd ha (notMem_empty a)⟩
  have hn : (0:ℝ) < S.card := by exact_mod_cast hSpos
  have hsmall : ∀ J ⊆ S, J.Nonempty → (Gᶜ.induce (J : Set V)).Connected →
      (J.card : ℝ) < S.card / k := by
    intro J hJS hJne hJc
    have := h J hJS hJne
    rw [lt_div_iff₀ hk0]
    by_contra hle
    push_neg at hle
    exact this (by linarith) hJc
  have hw : (0:ℝ) < S.card / (k : ℝ) ^ 2 := by positivity
  have hm : (0:ℝ) < S.card / k := by positivity
  have hsum : S.card / (k : ℝ) ^ 2 + ((k - 1 : ℕ) : ℝ) * (S.card / (k : ℝ) ^ 2 + S.card / k) ≤
      S.card := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    apply le_of_eq
    field_simp
    ring
  obtain ⟨B, hB, hBd⟩ := exists_closed_blocks Gᶜ S hsmall hw hm (k - 1) S (subset_refl _)
    (fun a _ c hc _ => hc) hsum
  refine ⟨B, ⟨fun i hi => (hB i (by omega)).1, fun i hi j hj hij => hBd i (by omega) j (by omega)
    hij, fun i hi => (hB i (by omega)).2.2⟩, ?_⟩
  intro i hi j hj hij a ha c hc
  have hdisj := hBd i (by omega) j (by omega) hij
  have hac : a ≠ c := fun hac => Finset.disjoint_left.mp hdisj ha (hac ▸ hc)
  by_contra hnadj
  have hcB : c ∈ B i := (hB i (by omega)).2.1 a ha c ((hB j (by omega)).1 hc)
    ((compl_adj G a c).mpr ⟨hac, hnadj⟩)
  exact Finset.disjoint_left.mp hdisj hcB hc

/-- `(1 - x) ^ ⌊1/x⌋ ≤ 1/2` for `0 < x < 1`: `⌊1/x⌋` steps that each remove an `x`-fraction
remove at least half. For greedy covering and random-sampling bounds. -/
theorem one_sub_pow_floor_inv_le {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    (1 - x) ^ ⌊1 / x⌋₊ ≤ 1 / 2 := by
  have h1x : 0 < 1 - x := by linarith
  have hk : 1 / x < (⌊1 / x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkx : 1 ≤ ((⌊1 / x⌋₊ : ℝ) + 1) * x := by rw [div_lt_iff₀ hx] at hk; linarith
  have hy : 0 ≤ x / (1 - x) := by positivity
  have hky : 1 ≤ (⌊1 / x⌋₊ : ℝ) * (x / (1 - x)) := by
    rw [show (⌊1 / x⌋₊ : ℝ) * (x / (1 - x)) = ⌊1 / x⌋₊ * x / (1 - x) by ring, le_div_iff₀ h1x]
    linarith
  have hb := one_add_mul_le_pow (show (-2:ℝ) ≤ x / (1 - x) by linarith) ⌊1 / x⌋₊
  have hprod : (1 - x) * (1 + x / (1 - x)) = 1 := by field_simp; ring
  have hpq : (1 - x) ^ ⌊1 / x⌋₊ * (1 + x / (1 - x)) ^ ⌊1 / x⌋₊ = 1 := by
    rw [← mul_pow, hprod, one_pow]
  have hpos : 0 ≤ (1 - x) ^ ⌊1 / x⌋₊ := by positivity
  nlinarith [mul_nonneg hpos (show (0:ℝ) ≤ (1 + x / (1 - x)) ^ ⌊1 / x⌋₊ - 2 by linarith)]

/-- Greedy covering: if every vertex of `B` has at least `x|A|` neighbours in a nonempty `A`,
then for every `k` some `A' ⊆ A` with at most `k` vertices leaves at most `(1-x)^k |B|` vertices
of `B` without a neighbour in `A'`. To dominate most of `B` with few vertices of `A`. -/
theorem exists_greedy_cover (G : SimpleGraph V) {x : ℝ} (hx1 : x ≤ 1) (A B : Finset V)
    (hA : A.Nonempty) (hB : ∀ b ∈ B, x * A.card ≤ ((A.filter (G.Adj b)).card : ℝ)) (k : ℕ) :
    ∃ A' ⊆ A, A'.card ≤ k ∧
      ((B.filter (fun b => ∀ a ∈ A', ¬ G.Adj a b)).card : ℝ) ≤ (1 - x) ^ k * B.card := by
  induction k with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨A', hA', hcard, hR⟩ := ih
    set R := B.filter (fun b => ∀ a ∈ A', ¬ G.Adj a b) with hRdef
    have hsum : x * A.card * R.card ≤ ∑ a ∈ A, ((R.filter (G.Adj a)).card : ℝ) := by
      have hc := sum_card_filter_adj_comm G A R
      have hc' : ∑ a ∈ A, ((R.filter (G.Adj a)).card : ℝ) =
          ∑ b ∈ R, ((A.filter (G.Adj b)).card : ℝ) := by exact_mod_cast hc.symm
      rw [hc']
      have : ∑ b ∈ R, x * (A.card : ℝ) ≤ ∑ b ∈ R, ((A.filter (G.Adj b)).card : ℝ) :=
        sum_le_sum fun b hb => hB b (mem_filter.mp hb).1
      simpa [mul_comm] using this
    obtain ⟨a, ha, hbig⟩ : ∃ a ∈ A, x * R.card ≤ ((R.filter (G.Adj a)).card : ℝ) := by
      by_contra hcon
      push_neg at hcon
      have := sum_lt_sum_of_nonempty hA hcon
      simp only [sum_const, nsmul_eq_mul] at this
      nlinarith
    refine ⟨insert a A', insert_subset ha hA', (card_insert_le _ _).trans (by omega), ?_⟩
    have hsub : B.filter (fun b => ∀ a' ∈ insert a A', ¬ G.Adj a' b) =
        R.filter (fun b => ¬ G.Adj a b) := by
      ext b
      simp only [hRdef, mem_filter, mem_insert, forall_eq_or_imp]
      tauto
    rw [hsub]
    have hsplit := card_filter_add_card_filter_not (s := R) (G.Adj a)
    have hsplit' : ((R.filter (G.Adj a)).card : ℝ) + (R.filter (fun b => ¬ G.Adj a b)).card =
        R.card := by exact_mod_cast hsplit
    have hx1' : 0 ≤ 1 - x := by linarith
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hR hx1']

/-- (4.2) Few apexes dominate half of `B`. -/
theorem lemma42 (G : SimpleGraph V) {x : ℝ} (hx : 0 < x) (hx2 : x < 1 / 2) (A B : Finset V)
    (hA : A.Nonempty) (hB : ∀ b ∈ B, x * A.card ≤ ((A.filter (G.Adj b)).card : ℝ)) :
    ∃ A' ⊆ A, (A'.card : ℝ) ≤ 1 / x ∧
      (B.card : ℝ) ≤ 2 * (B.filter (fun b => ∃ a ∈ A', G.Adj a b)).card := by
  obtain ⟨A', hA', hcard, hR⟩ := exists_greedy_cover G (by linarith) A B hA hB ⌊1 / x⌋₊
  refine ⟨A', hA', ?_, ?_⟩
  · calc (A'.card : ℝ) ≤ ⌊1 / x⌋₊ := by exact_mod_cast hcard
      _ ≤ 1 / x := Nat.floor_le (by positivity)
  · have hsplit := card_filter_add_card_filter_not (s := B)
      (fun b => ∃ a ∈ A', G.Adj a b)
    have hsplit' : ((B.filter (fun b => ∃ a ∈ A', G.Adj a b)).card : ℝ) +
        (B.filter (fun b => ∀ a ∈ A', ¬ G.Adj a b)).card = B.card := by
      push_neg at hsplit
      exact_mod_cast hsplit
    have hp := one_sub_pow_floor_inv_le hx (by linarith)
    have hB0 : (0:ℝ) ≤ B.card := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hp hB0]

/-- An induced path `v₀ v₁ v₂ v₃ v₄` inside `S` (the four path edges present, the six other
pairs non-adjacent) contradicts `P5`-freeness on `S`. To finish a proof that builds an induced
`P5`; distinctness follows from the adjacencies. -/
theorem not_freeOn_path5 (G : SimpleGraph V) (S : Finset V) {v₀ v₁ v₂ v₃ v₄ : V}
    (h0 : v₀ ∈ S) (h1 : v₁ ∈ S) (h2 : v₂ ∈ S) (h3 : v₃ ∈ S) (h4 : v₄ ∈ S)
    (e01 : G.Adj v₀ v₁) (e12 : G.Adj v₁ v₂) (e23 : G.Adj v₂ v₃) (e34 : G.Adj v₃ v₄)
    (n02 : ¬ G.Adj v₀ v₂) (n03 : ¬ G.Adj v₀ v₃) (n04 : ¬ G.Adj v₀ v₄) (n13 : ¬ G.Adj v₁ v₃)
    (n14 : ¬ G.Adj v₁ v₄) (n24 : ¬ G.Adj v₂ v₄) : ¬ FreeOn (pathGraph 5) G S := by
  have d01 : v₀ ≠ v₁ := e01.ne
  have d12 : v₁ ≠ v₂ := e12.ne
  have d23 : v₂ ≠ v₃ := e23.ne
  have d34 : v₃ ≠ v₄ := e34.ne
  have d02 : v₀ ≠ v₂ := fun h => n03 (h ▸ e23)
  have d03 : v₀ ≠ v₃ := fun h => n13 (h ▸ e01.symm)
  have d04 : v₀ ≠ v₄ := fun h => n14 (h ▸ e01.symm)
  have d13 : v₁ ≠ v₃ := fun h => n03 (h ▸ e01)
  have d14 : v₁ ≠ v₄ := fun h => n04 (h ▸ e01)
  have d24 : v₂ ≠ v₄ := fun h => n14 (h ▸ e12)
  intro hF
  apply hF
  refine ⟨⟨![v₀, v₁, v₂, v₃, v₄], ?_⟩, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i <;> simpa
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pathGraph_adj] <;>
      first
        | exact e01 | exact e12 | exact e23 | exact e34
        | exact e01.symm | exact e12.symm | exact e23.symm | exact e34.symm
        | exact n02 | exact n03 | exact n04 | exact n13 | exact n14 | exact n24
        | exact fun h => n02 h.symm | exact fun h => n03 h.symm | exact fun h => n04 h.symm
        | exact fun h => n13 h.symm | exact fun h => n14 h.symm | exact fun h => n24 h.symm

/-- Big component or anticomplete pair: a set `F` contains a connected `J` with `|F| ≤ 2|J|` and
no edge from `J` to `F ∖ J`, or two disjoint anticomplete subsets of size `≥ |F|/4`. (4.1 with
`k = 2` in the complement, then the whole component.) -/
theorem big_component_or_anti (G : SimpleGraph V) (F : Finset V) :
    (∃ J ⊆ F, (F.card : ℝ) ≤ 2 * J.card ∧ (G.induce (J : Set V)).Connected ∧
      ∀ a ∈ J, ∀ b ∈ F, G.Adj a b → b ∈ J) ∨
    ∃ A ⊆ F, ∃ B ⊆ F, Disjoint A B ∧ (F.card : ℝ) / 4 ≤ A.card ∧ (F.card : ℝ) / 4 ≤ B.card ∧
      Anticomplete G A B := by
  rcases lemma41 Gᶜ F 2 le_rfl with ⟨T, hTF, -, hcard, hTc⟩ | ⟨B, hB, hC⟩
  · rw [compl_compl] at hTc
    obtain ⟨J, hTJ, hJF, hJc, hJcl⟩ := exists_component G F T hTF hTc
    refine Or.inl ⟨J, hJF, ?_, hJc, hJcl⟩
    have : (T.card : ℝ) ≤ J.card := by exact_mod_cast card_le_card hTJ
    push_cast at hcard
    linarith
  · right
    have h4 : (F.card : ℝ) / ((2:ℕ) : ℝ) ^ 2 = F.card / 4 := by norm_num
    refine ⟨B 0, hB.sub 0 (by norm_num), B 1, hB.sub 1 (by norm_num),
      hB.disj 0 (by norm_num) 1 (by norm_num) (by norm_num), ?_, ?_, ?_⟩
    · rw [← h4]; exact hB.card 0 (by norm_num)
    · rw [← h4]; exact hB.card 1 (by norm_num)
    · intro a ha b hb hab
      exact ((compl_adj G a b).mp
        (hC 0 (by norm_num) 1 (by norm_num) (by norm_num) a ha b hb)).2 hab

/-- (4.4) A sparse `P5`-free set has an anticomplete pair of linear size. -/
theorem lemma44 (G : SimpleGraph V) (S : Finset V) (hS : FreeOn (pathGraph 5) G S)
    (h2 : 2 ≤ S.card) (hsp : MaxSparse G (1 / 32) S) :
    ∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧ (S.card : ℝ) / 32 ≤ A.card ∧ (S.card : ℝ) / 32 ≤ B.card ∧
      Anticomplete G A B := by
  have hdeg : ∀ x ∈ S, ∀ X ⊆ S, ((X.filter (G.Adj x)).card : ℝ) ≤ S.card / 32 := by
    intro x hx X hX
    have := hsp x hx
    have h' : ((X.filter (G.Adj x)).card : ℝ) ≤ (S.filter (G.Adj x)).card := by
      exact_mod_cast card_le_card (filter_subset_filter _ hX)
    linarith
  have hfin : ∀ F ⊆ S, (S.card : ℝ) / 8 ≤ F.card → (∃ A ⊆ F, ∃ B ⊆ F, Disjoint A B ∧
      (F.card : ℝ) / 4 ≤ A.card ∧ (F.card : ℝ) / 4 ≤ B.card ∧ Anticomplete G A B) →
      ∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧ (S.card : ℝ) / 32 ≤ A.card ∧
        (S.card : ℝ) / 32 ≤ B.card ∧ Anticomplete G A B := by
    rintro F hFS hF ⟨A, hA, B, hB, hAB, hAc, hBc, hanti⟩
    exact ⟨A, hA.trans hFS, B, hB.trans hFS, hAB, by linarith, by linarith, hanti⟩
  by_cases hS32 : (S.card : ℝ) < 32
  · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (by omega : 1 < S.card)
    have hna : ¬ G.Adj a b := by
      intro hadj
      have h1 := hdeg a ha S (subset_refl _)
      have : 0 < (S.filter (G.Adj a)).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hadj⟩⟩
      have : (1:ℝ) ≤ (S.filter (G.Adj a)).card := by exact_mod_cast this
      linarith
    refine ⟨{a}, singleton_subset_iff.mpr ha, {b}, singleton_subset_iff.mpr hb,
      disjoint_singleton.mpr hab, ?_, ?_, ?_⟩
    · rw [card_singleton]; push_cast; linarith
    · rw [card_singleton]; push_cast; linarith
    · intro x hx y hy
      rw [mem_singleton] at hx hy
      subst hx hy
      exact hna
  push_neg at hS32
  rcases big_component_or_anti G S with ⟨F, hFS, hFc, hFconn, -⟩ | hanti
  swap
  · exact hfin S (subset_refl _) (by linarith) hanti
  have hFcut := (connected_induce_iff_cut G F).mp hFconn
  obtain ⟨v, hvF⟩ := hFcut.1
  obtain ⟨A, hA⟩ : ∃ A, A = F.filter (G.Adj v) := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F', F' = F \ insert v A := ⟨_, rfl⟩
  have hAc : (A.card : ℝ) ≤ S.card / 32 := hA ▸ hdeg v (hFS hvF) F hFS
  have hF'v : ∀ x ∈ F', x ∈ F ∧ x ≠ v ∧ ¬ G.Adj v x := by
    intro x hx
    rw [hF', Finset.mem_sdiff, mem_insert, hA, mem_filter] at hx
    tauto
  have hF'c : (S.card : ℝ) * 14 / 32 ≤ F'.card := by
    have h1 : F.card ≤ F'.card + (insert v A).card := hF' ▸ card_le_card_sdiff_add_card
    have h2 : (insert v A).card ≤ A.card + 1 := card_insert_le _ _
    have : (F.card : ℝ) ≤ F'.card + A.card + 1 := by
      exact_mod_cast (by omega : F.card ≤ F'.card + A.card + 1)
    linarith
  have hF'S : F' ⊆ S := fun x hx => hFS (hF'v x hx).1
  rcases big_component_or_anti G F' with ⟨J, hJF', hJc, hJconn, hJcl⟩ | hanti
  swap
  · exact hfin F' hF'S (by linarith) hanti
  have hJcut := (connected_induce_iff_cut G J).mp hJconn
  have hJF : J ⊆ F := fun x hx => (hF'v x (hJF' hx)).1
  have hvJ : v ∉ J := fun h => (hF'v v (hJF' h)).2.1 rfl
  obtain ⟨z0, hz0J, u, huF, huJ, hz0u⟩ :=
    hFcut.2 J hJF hJcut.1 ⟨v, Finset.mem_sdiff.mpr ⟨hvF, hvJ⟩⟩
  have huF' : u ∉ F' := fun h => huJ (hJcl z0 hz0J u h hz0u)
  have hvu : G.Adj v u := by
    rw [hF', Finset.mem_sdiff, mem_insert, hA, mem_filter] at huF'
    push_neg at huF'
    rcases huF' huF with h | h
    · rw [h] at hz0u
      exact absurd hz0u.symm (hF'v z0 (hJF' hz0J)).2.2
    · exact h.2
  obtain ⟨Bs, hBs⟩ : ∃ Bs, Bs = J.filter (G.Adj u) := ⟨_, rfl⟩
  have hz0B : z0 ∈ Bs := hBs ▸ mem_filter.mpr ⟨hz0J, hz0u.symm⟩
  have hBc : (Bs.card : ℝ) ≤ S.card / 32 := hBs ▸ hdeg u (hFS huF) J (hJF.trans hFS)
  obtain ⟨J2, hJ2⟩ : ∃ J2, J2 = J \ Bs := ⟨_, rfl⟩
  have hJ2J : J2 ⊆ J := hJ2 ▸ sdiff_subset
  have hJ2c : (S.card : ℝ) * 6 / 32 ≤ J2.card := by
    have h1 : J.card ≤ J2.card + Bs.card := hJ2 ▸ card_le_card_sdiff_add_card
    have : (J.card : ℝ) ≤ J2.card + Bs.card := by exact_mod_cast h1
    linarith
  rcases big_component_or_anti G J2 with ⟨J', hJ'J2, hJ'c, hJ'conn, hJ'cl⟩ | hanti
  swap
  · exact hfin J2 (hJ2J.trans (hJF.trans hFS)) (by linarith) hanti
  have hJ'cut := (connected_induce_iff_cut G J').mp hJ'conn
  have hJ'J : J' ⊆ J := hJ'J2.trans hJ2J
  have hJ'B : ∀ x ∈ J', x ∉ Bs := fun x hx => by
    have := hJ'J2 hx
    rw [hJ2, Finset.mem_sdiff] at this
    exact this.2
  have hz0J' : z0 ∉ J' := fun h => hJ'B z0 h hz0B
  obtain ⟨z1, hz1J', w, hwJ, hwJ', hz1w⟩ :=
    hJcut.2 J' hJ'J hJ'cut.1 ⟨z0, Finset.mem_sdiff.mpr ⟨hz0J, hz0J'⟩⟩
  have hwB : w ∈ Bs := by
    by_contra hwB
    exact hwJ' (hJ'cl z1 hz1J' w (hJ2 ▸ Finset.mem_sdiff.mpr ⟨hwJ, hwB⟩) hz1w)
  have huw : G.Adj u w := by rw [hBs, mem_filter] at hwB; exact hwB.2
  obtain ⟨z2, hz2J', hz2⟩ : ∃ z2 ∈ J', ¬ G.Adj w z2 := by
    by_contra hcon
    push_neg at hcon
    have hfil : J'.filter (G.Adj w) = J' := filter_true_of_mem hcon
    have := hdeg w (hFS (hJF hwJ)) J' (hJ'J.trans (hJF.trans hFS))
    rw [hfil] at this
    linarith
  obtain ⟨z, hzX, z', hz'J', hz'X, hzz'⟩ := hJ'cut.2 (J'.filter (G.Adj w)) (filter_subset _ _)
    ⟨z1, mem_filter.mpr ⟨hz1J', hz1w.symm⟩⟩
    ⟨z2, Finset.mem_sdiff.mpr ⟨hz2J', fun h => hz2 (mem_filter.mp h).2⟩⟩
  obtain ⟨hzJ', hwz⟩ := mem_filter.mp hzX
  have hwz' : ¬ G.Adj w z' := fun h => hz'X (mem_filter.mpr ⟨hz'J', h⟩)
  have hnu : ∀ x ∈ J', ¬ G.Adj u x := fun x hx h =>
    hJ'B x hx (hBs ▸ mem_filter.mpr ⟨hJ'J hx, h⟩)
  have hnv : ∀ x ∈ J, ¬ G.Adj v x := fun x hx => (hF'v x (hJF' hx)).2.2
  exact absurd hS (not_freeOn_path5 G S (hFS hvF) (hFS huF) (hFS (hJF hwJ))
    (hFS (hJF (hJ'J hzJ'))) (hFS (hJF (hJ'J hz'J'))) hvu huw hwz hzz' (hnv w hwJ)
    (hnv z (hJ'J hzJ')) (hnv z' (hJ'J hz'J')) (hnu z hzJ') (hnu z' hz'J') hwz')

/-! ### Section 2: the comb lemma (4.3) -/

/-- A `(k, w)`-comb in `(A, B)`: distinct apexes `a i ∈ A`, disjoint blocks `C i ⊆ B` of size
`≥ w`, `a i` complete to `C i` and anticomplete to `C j` (`j ≠ i`). -/
structure IsComb (G : SimpleGraph V) (A B : Finset V) (a : ℕ → V) (C : ℕ → Finset V) (k : ℕ)
    (w : ℝ) : Prop where
  apex : ∀ i < k, a i ∈ A
  inj : ∀ i < k, ∀ j < k, a i = a j → i = j
  sub : ∀ i < k, C i ⊆ B
  disj : ∀ i < k, ∀ j < k, i ≠ j → Disjoint (C i) (C j)
  card : ∀ i < k, w ≤ ((C i).card : ℝ)
  adj : ∀ i < k, ∀ c ∈ C i, G.Adj (a i) c
  nonadj : ∀ i < k, ∀ j < k, i ≠ j → ∀ c ∈ C j, ¬ G.Adj (a i) c

/-- Reindexing a comb: apexes `f i ∈ A` and blocks `g i ⊆ B` indexed by a finite set `I` of
naturals (disjoint nonempty blocks of size `≥ w`, `f i` complete to `g i`, anticomplete to the
other blocks) give a `(|I|, w)`-comb indexed by `0, …, |I|-1`. Distinctness of the apexes follows
from the adjacencies. -/
theorem isComb_of_finset (G : SimpleGraph V) (A B : Finset V) (I : Finset ℕ) (f : ℕ → V)
    (g : ℕ → Finset V) {w : ℝ}
    (hA : ∀ i ∈ I, f i ∈ A) (hsub : ∀ i ∈ I, g i ⊆ B)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (g i) (g j))
    (hcard : ∀ i ∈ I, w ≤ ((g i).card : ℝ)) (hne : ∀ i ∈ I, (g i).Nonempty)
    (hadj : ∀ i ∈ I, ∀ c ∈ g i, G.Adj (f i) c)
    (hnon : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ c ∈ g j, ¬ G.Adj (f i) c) :
    ∃ a C, IsComb G A B a C I.card w := by
  let e : ℕ → ℕ := fun i => if h : i < I.card then I.orderEmbOfFin rfl ⟨i, h⟩ else 0
  have he : ∀ i < I.card, e i ∈ I := fun i h => by
    simp only [e, dif_pos h]; exact orderEmbOfFin_mem _ _ _
  have hinj : ∀ i < I.card, ∀ j < I.card, i ≠ j → e i ≠ e j := by
    intro i hi j hj hij h
    simp only [e, dif_pos hi, dif_pos hj] at h
    exact hij (Fin.mk.inj_iff.mp ((I.orderEmbOfFin rfl).injective h))
  refine ⟨fun i => f (e i), fun i => g (e i), ⟨fun i hi => hA _ (he i hi), ?_,
    fun i hi => hsub _ (he i hi),
    fun i hi j hj hij => hdisj _ (he i hi) _ (he j hj) (hinj i hi j hj hij),
    fun i hi => hcard _ (he i hi), fun i hi => hadj _ (he i hi),
    fun i hi j hj hij => hnon _ (he i hi) _ (he j hj) (hinj i hi j hj hij)⟩⟩
  intro i hi j hj h
  by_contra hij
  obtain ⟨c, hc⟩ := hne _ (he j hj)
  have h1 := hadj _ (he j hj) c hc
  rw [← h] at h1
  exact hnon _ (he i hi) _ (he j hj) (hinj i hi j hj hij) c hc h1

/-- Greedy private neighbourhoods: choose `a 0, a 1, …` in `A` such that each `a i` has at least
`t` neighbours in `D` not adjacent to the earlier `a j`, until every vertex of `A` has fewer than
`t` such neighbours. To build a sequence of apexes with disjoint private neighbourhoods. -/
theorem exists_greedy_private (G : SimpleGraph V) (A D : Finset V) (v₀ : V) {t : ℝ}
    (ht : 0 < t) :
    ∃ k : ℕ, ∃ a : ℕ → V, (∀ i < k, a i ∈ A ∧
      t ≤ ((D.filter (fun b => (∀ j < i, ¬ G.Adj (a j) b) ∧ G.Adj (a i) b)).card : ℝ)) ∧
      ∀ x ∈ A, ((D.filter (fun b => (∀ j < k, ¬ G.Adj (a j) b) ∧ G.Adj x b)).card : ℝ) < t := by
  have key : ∀ m : ℕ, (∃ k : ℕ, ∃ a : ℕ → V, (∀ i < k, a i ∈ A ∧
      t ≤ ((D.filter (fun b => (∀ j < i, ¬ G.Adj (a j) b) ∧ G.Adj (a i) b)).card : ℝ)) ∧
      ∀ x ∈ A, ((D.filter (fun b => (∀ j < k, ¬ G.Adj (a j) b) ∧ G.Adj x b)).card : ℝ) < t) ∨
      ∃ a : ℕ → V, (∀ i < m, a i ∈ A ∧
        t ≤ ((D.filter (fun b => (∀ j < i, ¬ G.Adj (a j) b) ∧ G.Adj (a i) b)).card : ℝ)) ∧
        m + (D.filter (fun b => ∀ j < m, ¬ G.Adj (a j) b)).card ≤ D.card := by
    intro m
    induction m with
    | zero => exact Or.inr ⟨fun _ => v₀, by simp, by simp⟩
    | succ m ih =>
      rcases ih with h | ⟨a, hval, hsize⟩
      · exact Or.inl h
      by_cases hstop : ∀ x ∈ A,
          ((D.filter (fun b => (∀ j < m, ¬ G.Adj (a j) b) ∧ G.Adj x b)).card : ℝ) < t
      · exact Or.inl ⟨m, a, hval, hstop⟩
      push_neg at hstop
      obtain ⟨x, hx, hxt⟩ := hstop
      right
      let a' : ℕ → V := fun i => if i < m then a i else x
      have ha' : ∀ j < m, a' j = a j := fun j hj => if_pos hj
      have ham : a' m = x := if_neg (lt_irrefl m)
      have hR : ∀ i ≤ m, ∀ b, (∀ j < i, ¬ G.Adj (a' j) b) ↔ (∀ j < i, ¬ G.Adj (a j) b) := by
        intro i hi b
        constructor
        · intro h j hj; rw [← ha' j (by omega)]; exact h j hj
        · intro h j hj; rw [ha' j (by omega)]; exact h j hj
      refine ⟨a', ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · rw [ha' i hi]
          refine ⟨(hval i hi).1, le_of_le_of_eq (hval i hi).2 ?_⟩
          congr 2
          exact filter_congr fun b _ => by rw [hR i hi.le b]
        · rw [ham]
          refine ⟨hx, le_of_le_of_eq hxt ?_⟩
          congr 2
          exact filter_congr fun b _ => by rw [hR i le_rfl b]
      · obtain ⟨b, hb⟩ : (D.filter (fun b => (∀ j < m, ¬ G.Adj (a j) b) ∧ G.Adj x b)).Nonempty := by
          rw [← card_pos]; exact_mod_cast lt_of_lt_of_le ht hxt
        rw [mem_filter] at hb
        have hss : D.filter (fun b => ∀ j < m + 1, ¬ G.Adj (a' j) b) ⊂
            D.filter (fun b => ∀ j < m, ¬ G.Adj (a j) b) := by
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨b, mem_filter.mpr ⟨hb.1, hb.2.1⟩, fun hb' => ?_⟩
            have := (mem_filter.mp hb').2 m (by omega)
            rw [ham] at this
            exact this hb.2.2
          · intro c hc
            rw [mem_filter] at hc ⊢
            exact ⟨hc.1, fun j hj => by rw [← ha' j hj]; exact hc.2 j (by omega)⟩
        have := card_lt_card hss
        omega
  rcases key (D.card + 1) with h | ⟨a, -, hsize⟩
  · exact h
  · omega

/-- Good indices (processed from the last one down): for apexes `a i` (`i < k`) with sets `P i`
such that `a j` has no neighbour in `P i` for `j < i`, some `I ⊆ range k` has, for `i ∈ I`, at
least `t/2` vertices of `P i` not adjacent to the other `a l` (`l ∈ I`), and, for `i ∉ I`, fewer
than `t/2` vertices of `P i` not adjacent to any `a l` (`l ∈ I`). The selection step of the comb
lemma. -/
theorem exists_good_indices (G : SimpleGraph V) (a : ℕ → V) (k : ℕ) (P : ℕ → Finset V) (t : ℝ)
    (hP : ∀ i < k, ∀ j < i, ∀ b ∈ P i, ¬ G.Adj (a j) b) :
    ∃ I ⊆ range k, (∀ i ∈ I, t / 2 ≤
        (((P i).filter (fun b => ∀ l ∈ I, l ≠ i → ¬ G.Adj (a l) b)).card : ℝ)) ∧
      ∀ i < k, i ∉ I → (((P i).filter (fun b => ¬ ∃ l ∈ I, G.Adj (a l) b)).card : ℝ) < t / 2 := by
  have key : ∀ m j, j + m = k → ∃ I : Finset ℕ, (∀ i ∈ I, j ≤ i ∧ i < k) ∧
      (∀ i ∈ I, t / 2 ≤
        (((P i).filter (fun b => ∀ l ∈ I, l ≠ i → ¬ G.Adj (a l) b)).card : ℝ)) ∧
      ∀ i, j ≤ i → i < k → i ∉ I →
        (((P i).filter (fun b => ¬ ∃ l ∈ I, G.Adj (a l) b)).card : ℝ) < t / 2 := by
    intro m
    induction m with
    | zero =>
      intro j hj
      exact ⟨∅, by simp, by simp, fun i hi hik _ => by omega⟩
    | succ m ih =>
      intro j hj
      obtain ⟨I, hIr, hIk, hIn⟩ := ih (j + 1) (by omega)
      by_cases h : t / 2 ≤ (((P j).filter (fun b => ¬ ∃ l ∈ I, G.Adj (a l) b)).card : ℝ)
      · refine ⟨insert j I, ?_, ?_, ?_⟩
        · intro i hi
          rcases mem_insert.mp hi with rfl | hi
          · omega
          · have := hIr i hi; omega
        · intro i hi
          rcases mem_insert.mp hi with rfl | hi
          · refine h.trans ?_
            exact_mod_cast card_le_card (fun b hb => by
              rw [mem_filter] at hb ⊢
              exact ⟨hb.1, fun l hl hli hadj =>
                hb.2 ⟨l, (mem_insert.mp hl).resolve_left hli, hadj⟩⟩)
          · refine (hIk i hi).trans ?_
            have hji : j < i := (hIr i hi).1
            have hik : i < k := (hIr i hi).2
            exact_mod_cast card_le_card (fun b hb => by
              rw [mem_filter] at hb ⊢
              refine ⟨hb.1, fun l hl hli => ?_⟩
              rcases mem_insert.mp hl with rfl | hl
              · exact hP i hik l hji b hb.1
              · exact hb.2 l hl hli)
        · intro i hji hik hi
          have hiI : i ∉ I := fun h' => hi (mem_insert_of_mem h')
          have hij : i ≠ j := fun h' => hi (h' ▸ mem_insert_self j I)
          refine lt_of_le_of_lt ?_ (hIn i (by omega) hik hiI)
          exact_mod_cast card_le_card (fun b hb => by
            rw [mem_filter] at hb ⊢
            exact ⟨hb.1, fun ⟨l, hl, hadj⟩ => hb.2 ⟨l, mem_insert_of_mem hl, hadj⟩⟩)
      · refine ⟨I, fun i hi => ⟨by have := (hIr i hi).1; omega, (hIr i hi).2⟩, hIk, ?_⟩
        intro i hji hik hiI
        rcases eq_or_lt_of_le hji with rfl | hlt
        · exact not_le.mp h
        · exact hIn i hlt hik hiI
  obtain ⟨I, hIr, hIk, hIn⟩ := key k 0 (by omega)
  exact ⟨I, fun i hi => mem_range.mpr (hIr i hi).2, hIk,
    fun i hik hi => hIn i (Nat.zero_le _) hik hi⟩

/-- Counting the good indices: if the private sets `P i ⊆ N(a i) ∩ D` (`i < k`) are pairwise
disjoint with `|P i| ≥ t`, each `a i` has `≤ 3t/2` neighbours in `D`, and each index outside
`I` has fewer than `t/2` vertices of `P i` not adjacent to `{a l : l ∈ I}`, then `k ≤ 2|I|`. -/
theorem card_le_two_mul_good (G : SimpleGraph V) (D : Finset V) (a : ℕ → V) (P : ℕ → Finset V)
    (k : ℕ) {t : ℝ} (ht : 0 < t) (I : Finset ℕ) (hI : I ⊆ range k)
    (hPsub : ∀ i < k, P i ⊆ D.filter (G.Adj (a i)))
    (hPcard : ∀ i < k, t ≤ ((P i).card : ℝ))
    (hdeg : ∀ i < k, ((D.filter (G.Adj (a i))).card : ℝ) ≤ 3 / 2 * t)
    (hdisj : ∀ i < k, ∀ j < k, i ≠ j → Disjoint (P i) (P j))
    (hnk : ∀ i < k, i ∉ I →
      (((P i).filter (fun b => ¬ ∃ l ∈ I, G.Adj (a l) b)).card : ℝ) < t / 2) :
    (k : ℝ) ≤ 2 * I.card := by
  set J := range k \ I with hJ
  set Q : ℕ → Finset V := fun i => (P i).filter (fun b => ∃ l ∈ I, G.Adj (a l) b) with hQ
  have hJk : ∀ i ∈ J, i < k ∧ i ∉ I := fun i hi => by
    rw [hJ, Finset.mem_sdiff, mem_range] at hi; exact hi
  have h1 : ∀ i ∈ J, t / 2 ≤ ((Q i).card : ℝ) := by
    intro i hi
    obtain ⟨hik, hiI⟩ := hJk i hi
    have hs := card_filter_add_card_filter_not (s := P i) (fun b => ∃ l ∈ I, G.Adj (a l) b)
    have hs' : ((Q i).card : ℝ) +
        ((P i).filter (fun b => ¬ ∃ l ∈ I, G.Adj (a l) b)).card = (P i).card := by
      exact_mod_cast hs
    linarith [hnk i hik hiI, hPcard i hik]
  have h2 : (J.card : ℝ) * (t / 2) ≤ ∑ i ∈ J, ((Q i).card : ℝ) := by
    have := sum_le_sum h1
    simpa [sum_const, nsmul_eq_mul] using this
  have h3 : ∑ i ∈ J, (Q i).card = (J.biUnion Q).card := by
    rw [card_biUnion]
    intro i hi j hj hij
    exact disjoint_filter_filter (hdisj i (hJk i hi).1 j (hJk j hj).1 hij)
  have h4 : J.biUnion Q ⊆ I.biUnion (fun l => D.filter (G.Adj (a l)) \ P l) := by
    intro b hb
    rw [mem_biUnion] at hb
    obtain ⟨i, hi, hbQ⟩ := hb
    obtain ⟨hbP, l, hl, hadj⟩ := mem_filter.mp hbQ
    have hlk : l < k := mem_range.mp (hI hl)
    have hil : i ≠ l := fun h => (hJk i hi).2 (h ▸ hl)
    rw [mem_biUnion]
    refine ⟨l, hl, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp (hPsub i (hJk i hi).1 hbP)).1, hadj⟩
    · exact Finset.disjoint_left.mp (hdisj i (hJk i hi).1 l hlk hil) hbP
  have h5 : ((I.biUnion (fun l => D.filter (G.Adj (a l)) \ P l)).card : ℝ) ≤
      I.card * (t / 2) := by
    have hle' : ((I.biUnion (fun l => D.filter (G.Adj (a l)) \ P l)).card : ℝ) ≤
        ∑ l ∈ I, ((D.filter (G.Adj (a l)) \ P l).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    refine hle'.trans ?_
    have : ∀ l ∈ I, ((D.filter (G.Adj (a l)) \ P l).card : ℝ) ≤ t / 2 := by
      intro l hl
      have hlk : l < k := mem_range.mp (hI hl)
      have hc := card_sdiff_add_card_eq_card (hPsub l hlk)
      have hc' : ((D.filter (G.Adj (a l)) \ P l).card : ℝ) + (P l).card =
          (D.filter (G.Adj (a l))).card := by exact_mod_cast hc
      linarith [hdeg l hlk, hPcard l hlk]
    have := sum_le_sum this
    simpa [sum_const, nsmul_eq_mul] using this
  have h6 : (J.card : ℝ) + I.card = k := by
    have := card_sdiff_add_card_eq_card hI
    rw [card_range] at this
    exact_mod_cast this
  have h7 : ((J.biUnion Q).card : ℝ) ≤
      (I.biUnion (fun l => D.filter (G.Adj (a l)) \ P l)).card := by
    exact_mod_cast card_le_card h4
  have h3' : ∑ i ∈ J, ((Q i).card : ℝ) = (J.biUnion Q).card := by exact_mod_cast h3
  have hJI : (J.card : ℝ) ≤ I.card := by
    have : (J.card : ℝ) * (t / 2) ≤ I.card * (t / 2) := by linarith
    exact le_of_mul_le_mul_right this (by linarith)
  linarith

/-- One layer of the comb lemma: if every vertex of `A` has `≤ 3t/2` neighbours in `D ⊆ B`, then
either there is a `(k, |B|/k²)`-comb, or a set `U ⊆ D` with `|U|² ≤ 18 |B| t` after whose removal
every vertex of `A` has `≤ t` neighbours in `D ∖ U`. -/
theorem comb_layer (G : SimpleGraph V) (A B D : Finset V) (v₀ : V) (hDB : D ⊆ B) {t : ℝ}
    (ht : 0 < t) (hdeg : ∀ x ∈ A, ((D.filter (G.Adj x)).card : ℝ) ≤ 3 / 2 * t) :
    (∃ U ⊆ D, (U.card : ℝ) ^ 2 ≤ 18 * B.card * t ∧
      ∀ x ∈ A, (((D \ U).filter (G.Adj x)).card : ℝ) ≤ t) ∨
    ∃ k ≥ 1, ∃ a C, IsComb G A B a C k (B.card / (k : ℝ) ^ 2) := by
  obtain ⟨k, a, hval, hstop⟩ := exists_greedy_private G A D v₀ ht
  set P : ℕ → Finset V := fun i =>
    D.filter (fun b => (∀ j < i, ¬ G.Adj (a j) b) ∧ G.Adj (a i) b) with hPdef
  have hPmem : ∀ i b, b ∈ P i ↔ b ∈ D ∧ (∀ j < i, ¬ G.Adj (a j) b) ∧ G.Adj (a i) b :=
    fun i b => by simp [hPdef]
  have hPsub : ∀ i < k, P i ⊆ D.filter (G.Adj (a i)) := fun i _ b hb => by
    rw [hPmem] at hb; exact mem_filter.mpr ⟨hb.1, hb.2.2⟩
  have hPnon : ∀ i < k, ∀ j < i, ∀ b ∈ P i, ¬ G.Adj (a j) b := fun i _ j hj b hb =>
    ((hPmem i b).mp hb).2.1 j hj
  have hPadj : ∀ i, ∀ b ∈ P i, G.Adj (a i) b := fun i b hb => ((hPmem i b).mp hb).2.2
  have hdisj : ∀ i < k, ∀ j < k, i ≠ j → Disjoint (P i) (P j) := by
    intro i hi j hj hij
    rw [Finset.disjoint_left]
    intro b hbi hbj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hPnon j hj i h b hbj (hPadj i b hbi)
    · exact hPnon i hi j h b hbi (hPadj j b hbj)
  have hPcard : ∀ i < k, t ≤ ((P i).card : ℝ) := fun i hi => (hval i hi).2
  obtain ⟨I, hIk, hkept, hnk⟩ := exists_good_indices G a k P t hPnon
  have hk2 := card_le_two_mul_good G D a P k ht I hIk hPsub hPcard
    (fun i hi => hdeg _ (hval i hi).1) hdisj hnk
  by_cases hcomb : 1 ≤ I.card ∧ (B.card : ℝ) ≤ (I.card : ℝ) ^ 2 * (t / 2)
  · right
    refine ⟨I.card, hcomb.1, ?_⟩
    have hIpos : (0:ℝ) < (I.card : ℝ) ^ 2 := by
      have : (1:ℝ) ≤ I.card := by exact_mod_cast hcomb.1
      positivity
    have hw : (B.card : ℝ) / (I.card : ℝ) ^ 2 ≤ t / 2 := by
      rw [div_le_iff₀ hIpos]; linarith [hcomb.2]
    have hIk' : ∀ i ∈ I, i < k := fun i hi => mem_range.mp (hIk hi)
    apply isComb_of_finset G A B I a
      (fun i => (P i).filter (fun b => ∀ l ∈ I, l ≠ i → ¬ G.Adj (a l) b))
    · exact fun i hi => (hval i (hIk' i hi)).1
    · intro i hi b hb
      exact hDB (mem_filter.mp (hPsub i (hIk' i hi) (mem_filter.mp hb).1)).1
    · intro i hi j hj hij
      exact disjoint_filter_filter (hdisj i (hIk' i hi) j (hIk' j hj) hij)
    · exact fun i hi => hw.trans (hkept i hi)
    · intro i hi
      have : (0:ℝ) < ((P i).filter (fun b => ∀ l ∈ I, l ≠ i → ¬ G.Adj (a l) b)).card :=
        lt_of_lt_of_le (by linarith) (hkept i hi)
      exact card_pos.mp (by exact_mod_cast this)
    · intro i hi c hc
      exact hPadj i c (mem_filter.mp hc).1
    · intro i hi j hj hij c hc
      exact (mem_filter.mp hc).2 i hi hij
  · left
    refine ⟨D.filter (fun b => ∃ j < k, G.Adj (a j) b), filter_subset _ _, ?_, ?_⟩
    · have hU : ((D.filter (fun b => ∃ j < k, G.Adj (a j) b)).card : ℝ) ≤ k * (3 / 2 * t) := by
        have hsub : D.filter (fun b => ∃ j < k, G.Adj (a j) b) ⊆
            (range k).biUnion (fun j => D.filter (G.Adj (a j))) := by
          intro b hb
          rw [mem_filter] at hb
          obtain ⟨j, hj, hadj⟩ := hb.2
          exact mem_biUnion.mpr ⟨j, mem_range.mpr hj, mem_filter.mpr ⟨hb.1, hadj⟩⟩
        have h1' : ((D.filter (fun b => ∃ j < k, G.Adj (a j) b)).card : ℝ) ≤
            ∑ j ∈ range k, ((D.filter (G.Adj (a j))).card : ℝ) := by
          exact_mod_cast (card_le_card hsub).trans card_biUnion_le
        refine h1'.trans ?_
        have := sum_le_sum (fun j (hj : j ∈ range k) => hdeg _ (hval j (mem_range.mp hj)).1)
        simpa [sum_const, nsmul_eq_mul] using this
      set u := ((D.filter (fun b => ∃ j < k, G.Adj (a j) b)).card : ℝ)
      have hu0 : 0 ≤ u := by positivity
      have hB0 : (0:ℝ) ≤ B.card := by positivity
      rcases Nat.eq_zero_or_pos I.card with h0 | hpos
      · have hk0 : (k:ℝ) ≤ 0 := by rw [h0] at hk2; simpa using hk2
        have : u ≤ 0 := by nlinarith
        nlinarith
      · have hlt : (I.card : ℝ) ^ 2 * (t / 2) < B.card := by
          by_contra hle
          exact hcomb ⟨hpos, not_lt.mp hle⟩
        have hu' : u ≤ 3 * I.card * t := by nlinarith
        nlinarith [mul_le_mul hu' hu' hu0 (by positivity), mul_lt_mul_of_pos_right hlt ht]
    · intro x hx
      have heq : (D \ D.filter (fun b => ∃ j < k, G.Adj (a j) b)).filter (G.Adj x) =
          D.filter (fun b => (∀ j < k, ¬ G.Adj (a j) b) ∧ G.Adj x b) := by
        ext b
        simp only [Finset.mem_sdiff, mem_filter, not_and, not_exists]
        constructor
        · rintro ⟨⟨hb, hn⟩, hx⟩; exact ⟨hb, hn hb, hx⟩
        · rintro ⟨hb, hn, hx⟩; exact ⟨⟨hb, fun _ => hn⟩, hx⟩
      rw [heq]; exact (hstop x hx).le

/-- The comb lemma by induction on the number of layers: if every vertex of `A` has `≤ δ`
neighbours in `D ⊆ B` and `δ < (3/2)^N`, then at most `20 √(|B| δ)` vertices of `D` have a
neighbour in `A`, or there is a `(k, |B|/k²)`-comb. -/
theorem comb_aux (G : SimpleGraph V) (A B : Finset V) (v₀ : V) (N : ℕ) :
    ∀ D ⊆ B, ∀ δ : ℝ, 0 < δ → δ < (3 / 2 : ℝ) ^ N →
    (∀ x ∈ A, ((D.filter (G.Adj x)).card : ℝ) ≤ δ) →
    ((D.filter (fun b => ∃ a ∈ A, G.Adj a b)).card : ℝ) ≤ 20 * √(B.card * δ) ∨
    ∃ k ≥ 1, ∃ a C, IsComb G A B a C k (B.card / (k : ℝ) ^ 2) := by
  induction N with
  | zero =>
    intro D hD δ hδ hδ1 hdeg
    left
    have hempty : D.filter (fun b => ∃ a ∈ A, G.Adj a b) = ∅ := by
      rw [filter_eq_empty_iff]
      rintro b hb ⟨x, hx, hxb⟩
      have h1 := hdeg x hx
      have : 0 < (D.filter (G.Adj x)).card := card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hxb⟩⟩
      have : (1:ℝ) ≤ (D.filter (G.Adj x)).card := by exact_mod_cast this
      norm_num at hδ1
      linarith
    rw [hempty]
    simp only [card_empty, Nat.cast_zero]
    positivity
  | succ N ih =>
    intro D hD δ hδ hδN hdeg
    have ht : 0 < 2 / 3 * δ := by positivity
    rcases comb_layer G A B D v₀ hD ht (fun x hx => by have := hdeg x hx; linarith) with
      ⟨U, hUD, hU2, hres⟩ | hc
    · rcases ih (D \ U) (sdiff_subset.trans hD) (2 / 3 * δ) ht
          (by rw [pow_succ] at hδN; linarith) hres with h | hc
      · left
        have hsplit : D.filter (fun b => ∃ a ∈ A, G.Adj a b) ⊆
            U ∪ (D \ U).filter (fun b => ∃ a ∈ A, G.Adj a b) := by
          intro b hb
          rw [mem_filter] at hb
          by_cases hbU : b ∈ U
          · exact mem_union_left _ hbU
          · exact mem_union_right _ (mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb.1, hbU⟩, hb.2⟩)
        have hc1 : ((D.filter (fun b => ∃ a ∈ A, G.Adj a b)).card : ℝ) ≤
            U.card + ((D \ U).filter (fun b => ∃ a ∈ A, G.Adj a b)).card := by
          exact_mod_cast (card_le_card hsplit).trans (card_union_le _ _)
        have hB0 : (0:ℝ) ≤ B.card := by positivity
        have hs2 : √(B.card * δ) ^ 2 = B.card * δ := sq_sqrt (by positivity)
        have hX2 : √(B.card * (2 / 3 * δ)) ^ 2 = B.card * (2 / 3 * δ) := sq_sqrt (by positivity)
        have hs0 := sqrt_nonneg (B.card * δ)
        have hX0 := sqrt_nonneg (B.card * (2 / 3 * δ))
        have hU0 : (0:ℝ) ≤ U.card := by positivity
        have hUX : (U.card : ℝ) ≤ 4.25 * √(B.card * (2 / 3 * δ)) := by
          nlinarith [sq_nonneg ((U.card : ℝ) - 4.25 * √(B.card * (2 / 3 * δ)))]
        have hXs : √(B.card * (2 / 3 * δ)) ≤ 0.82 * √(B.card * δ) := by
          nlinarith [sq_nonneg (√(B.card * (2 / 3 * δ)) - 0.82 * √(B.card * δ))]
        nlinarith
      · exact Or.inr hc
    · exact Or.inr hc

/-- (4.3) The comb lemma (CSSS, Lemma 2.1 with `d = 1/2`). -/
theorem comb (G : SimpleGraph V) (A B : Finset V) (hAB : Disjoint A B) {Δ : ℝ} (hΔ : 0 < Δ)
    (hdeg : ∀ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) ≤ Δ) :
    ((B.filter (fun b => ∃ a ∈ A, G.Adj a b)).card : ℝ) ≤ 20 * √(B.card * Δ) ∨
    ∃ k ≥ 1, ∃ a C, IsComb G A B a C k (B.card / (k : ℝ) ^ 2) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · left
    rw [Finset.eq_empty_of_isEmpty B]
    simp
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt Δ (by norm_num : (1:ℝ) < 3 / 2)
  exact comb_aux G A B v₀ N B subset_rfl Δ hΔ hN hdeg

/-! ### Section 3: 5.2 -/

/-- Markov count for degrees: if every vertex of `P` has at least `t` neighbours in `N`, then
`t |P|` is at most the number of edges between `N` and `P`, counted from `N`. To bound how many
vertices have many neighbours in a set. -/
theorem mul_card_le_sum_of_le_deg (G : SimpleGraph V) (P N : Finset V) {t : ℝ}
    (h : ∀ u ∈ P, t ≤ ((N.filter (G.Adj u)).card : ℝ)) :
    t * P.card ≤ ∑ b ∈ N, ((P.filter (G.Adj b)).card : ℝ) := by
  have hc := sum_card_filter_adj_comm G P N
  have hc' : ∑ b ∈ N, ((P.filter (G.Adj b)).card : ℝ) =
      ∑ a ∈ P, ((N.filter (G.Adj a)).card : ℝ) := by exact_mod_cast hc
  rw [hc']
  have : ∑ a ∈ P, t ≤ ∑ a ∈ P, ((N.filter (G.Adj a)).card : ℝ) := sum_le_sum h
  simpa [mul_comm] using this

/-- A vertex `u` outside an anticonnected set `D` (`Gᶜ[D]` connected) with a neighbour and a
non-neighbour in `D` has them non-adjacent: `w, z ∈ D` with `u ~ w`, `u ≁ z` and `w ≁ z`
(`w ≠ z`). To build a house or a `P5` from a mixed vertex. -/
theorem exists_mixed_nonadj (G : SimpleGraph V) (D : Finset V)
    (hD : (Gᶜ.induce (D : Set V)).Connected) {u w z : V} (hw : w ∈ D) (hz : z ∈ D)
    (huw : G.Adj u w) (huz : ¬ G.Adj u z) :
    ∃ w' ∈ D, ∃ z' ∈ D, G.Adj u w' ∧ ¬ G.Adj u z' ∧ Gᶜ.Adj w' z' := by
  obtain ⟨c, hcD, hcX, d, hdD, hdX, hcd⟩ := exists_adj_cross_of_reachable Gᶜ D
    (D.filter (G.Adj u)) hw hz (hD.preconnected _ _) (mem_filter.mpr ⟨hw, huw⟩)
    (fun h => huz (mem_filter.mp h).2)
  exact ⟨c, hcD, d, hdD, (mem_filter.mp hcX).2, fun h => hdX (mem_filter.mpr ⟨hdD, h⟩), hcd⟩

/-- The house on five vertices of `S`: `v` adjacent to `u, w, z`; `a` adjacent to `w, z`; `u ~ w`;
and the non-edges `va`, `au`, `uz`, `wz` (the complement is the path `v a u z w`). It contradicts
house-freeness on `S`. -/
theorem not_freeOn_house (G : SimpleGraph V) (S : Finset V) (hS : FreeOn house G S)
    {v a u w z : V} (hv : v ∈ S) (ha : a ∈ S) (hu : u ∈ S) (hw : w ∈ S) (hz : z ∈ S)
    (hva : v ≠ a) (hau : a ≠ u) (huz : u ≠ z) (hwz : Gᶜ.Adj w z)
    (evu : G.Adj v u) (evw : G.Adj v w) (evz : G.Adj v z) (eaw : G.Adj a w) (eaz : G.Adj a z)
    (euw : G.Adj u w) (nva : ¬ G.Adj v a) (nau : ¬ G.Adj a u) (nuz : ¬ G.Adj u z) : False := by
  have hP : FreeOn (pathGraph 5) Gᶜ S := by
    have h := freeOn_compl (H := pathGraph 5) (G := Gᶜ) (S := S)
    rw [compl_compl] at h
    exact h.mp hS
  have nc : ∀ {p q : V}, G.Adj p q → ¬ Gᶜ.Adj p q := fun hpq h => ((compl_adj G _ _).mp h).2 hpq
  exact not_freeOn_path5 Gᶜ S hv ha hu hz hw ((compl_adj G v a).mpr ⟨hva, nva⟩)
    ((compl_adj G a u).mpr ⟨hau, nau⟩) ((compl_adj G u z).mpr ⟨huz, nuz⟩) hwz.symm
    (nc evu) (nc evz) (nc evw) (nc eaz) (nc eaw) (nc euw) hP

/-- Two sets, `P` nonempty, with no vertex of either mixed on the other (each vertex is complete
or anticomplete to the other set) are complete or anticomplete to each other. To get a pure pair from "no mixed vertex". -/
theorem complete_or_anticomplete_of_no_mixed (G : SimpleGraph V) (P Q : Finset V)
    (hP : P.Nonempty) (hPQ : ∀ u ∈ P, (∀ c ∈ Q, G.Adj u c) ∨ ∀ c ∈ Q, ¬ G.Adj u c)
    (hQP : ∀ u ∈ Q, (∀ c ∈ P, G.Adj u c) ∨ ∀ c ∈ P, ¬ G.Adj u c) :
    Complete G P Q ∨ Anticomplete G P Q := by
  obtain ⟨p₀, hp₀⟩ := hP
  rcases hPQ p₀ hp₀ with h | h
  · left
    intro p hp q hq
    rcases hQP q hq with h' | h'
    · exact (h' p hp).symm
    · exact absurd (h q hq).symm (h' p₀ hp₀)
  · right
    intro p hp q hq hpq
    rcases hQP q hq with h' | h'
    · exact h q hq (h' p₀ hp₀).symm
    · exact h' p hp hpq.symm

/-- (Claim 5.2.1) In a `y³`-sparse set `S` with a vertex `v` of degree `> 2y⁴|S|` and no pair
`X, Y` as in outcome (iii) of 5.2: sets `A` of non-neighbours of `v` (`|A| > 0`) and
`B ⊆ N(v)` with `|B| ≥ y⁴|S|`, `A` being `y²`-sparse to `B` and every vertex of `B` having at
least `x²|A|` neighbours in `A`. -/
theorem claim521 (G : SimpleGraph V) (S : Finset V) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2⁻¹ ^ 8) (hsp : MaxSparse G (y ^ 3) S)
    (hcard : (1 / y) ^ 4 ≤ (S.card : ℝ)) {v : V} (hv : v ∈ S)
    (hN : 2 * y ^ 4 * S.card < ((S.filter (G.Adj v)).card : ℝ))
    (h3 : ¬ ∃ X ⊆ S, ∃ Y ⊆ S, Disjoint X Y ∧ y ^ 4 * S.card ≤ X.card ∧
      (1 - 4 * y) * S.card ≤ Y.card ∧ SparseTo G x Y X) :
    ∃ A ⊆ S, ∃ B ⊆ S.filter (G.Adj v), A.Nonempty ∧ (∀ a ∈ A, a ≠ v ∧ ¬ G.Adj v a) ∧
      y ^ 4 * S.card ≤ B.card ∧
      (∀ a ∈ A, ((B.filter (G.Adj a)).card : ℝ) ≤ y ^ 2 * B.card) ∧
      (∀ b ∈ B, x ^ 2 * A.card ≤ ((A.filter (G.Adj b)).card : ℝ)) := by
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hy1 : y ≤ 1 / 256 := by norm_num at hy; linarith
  have hS0 : (0:ℝ) ≤ S.card := by positivity
  have hS1 : 1 ≤ y ^ 4 * S.card := by
    have h1 : (1 / y) ^ 4 * y ^ 4 = 1 := by field_simp
    nlinarith [pow_pos hy0 4]
  set N := S.filter (G.Adj v) with hNdef
  have hNS : N ⊆ S := filter_subset _ _
  have hNy : (N.card : ℝ) ≤ y ^ 3 * S.card := hsp v hv
  set R := S.filter (fun u => u ≠ v ∧ ¬ G.Adj v u) with hRdef
  have hRS : R ⊆ S := filter_subset _ _
  have hR : (S.card : ℝ) ≤ R.card + N.card + 1 := by
    have hsub : S ⊆ R ∪ insert v N := by
      intro u hu
      by_cases huv : u = v
      · exact mem_union_right _ (huv ▸ mem_insert_self v N)
      by_cases hadj : G.Adj v u
      · exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨hu, hadj⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨hu, huv, hadj⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_insert_le v N
    have : S.card ≤ R.card + N.card + 1 := by omega
    exact_mod_cast this
  set A := R.filter (fun u => ((N.filter (G.Adj u)).card : ℝ) < y ^ 2 / 2 * N.card) with hAdef
  set A' := R.filter (fun u => ¬ ((N.filter (G.Adj u)).card : ℝ) < y ^ 2 / 2 * N.card)
    with hA'def
  have hAR : A ⊆ R := filter_subset _ _
  have hAS : A ⊆ S := hAR.trans hRS
  have hNpos : (0:ℝ) < N.card := by nlinarith
  have hA' : (A'.card : ℝ) ≤ 2 * y * S.card := by
    have h1 := mul_card_le_sum_of_le_deg G A' N (t := y ^ 2 / 2 * N.card)
      (fun u hu => le_of_not_gt (mem_filter.mp hu).2)
    have h2 : ∑ b ∈ N, ((A'.filter (G.Adj b)).card : ℝ) ≤ ∑ b ∈ N, y ^ 3 * (S.card : ℝ) := by
      apply sum_le_sum
      intro b hb
      have : ((A'.filter (G.Adj b)).card : ℝ) ≤ (S.filter (G.Adj b)).card := by
        exact_mod_cast card_le_card (filter_subset_filter _ ((filter_subset _ _).trans hRS))
      exact this.trans (hsp b (hNS hb))
    rw [sum_const, nsmul_eq_mul] at h2
    have hp : 0 < y ^ 2 / 2 * N.card := by positivity
    have h4 : y ^ 2 / 2 * N.card * A'.card ≤ y ^ 2 / 2 * N.card * (2 * y * S.card) := by
      nlinarith
    exact le_of_mul_le_mul_left h4 hp
  have hAA' : (A.card : ℝ) + A'.card = R.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := R) _
  have hy3 : y ^ 3 ≤ y / 2 := by nlinarith [pow_pos hy0 2]
  have hy4 : y ^ 4 ≤ y / 2 := by nlinarith [pow_pos hy0 3]
  have hA : (1 - 3 * y) * S.card ≤ A.card := by
    nlinarith [mul_le_mul_of_nonneg_right hy3 hS0, mul_le_mul_of_nonneg_right hy4 hS0]
  have hApos : (0:ℝ) < A.card := by nlinarith
  set N' := N.filter (fun b => ((A.filter (G.Adj b)).card : ℝ) < x ^ 2 * A.card) with hN'def
  set B := N.filter (fun b => ¬ ((A.filter (G.Adj b)).card : ℝ) < x ^ 2 * A.card) with hBdef
  have hAv : ∀ a ∈ A, a ≠ v ∧ ¬ G.Adj v a := fun a ha => (mem_filter.mp (hAR ha)).2
  by_cases hN' : y ^ 4 * S.card ≤ N'.card
  · exfalso
    apply h3
    set Y := A.filter (fun a => ((N'.filter (G.Adj a)).card : ℝ) ≤ x * N'.card) with hYdef
    set Z := A.filter (fun a => ¬ ((N'.filter (G.Adj a)).card : ℝ) ≤ x * N'.card) with hZdef
    have hN'pos : (0:ℝ) < N'.card := by linarith
    have hZ : (Z.card : ℝ) ≤ x * A.card := by
      have h1 := mul_card_le_sum_of_le_deg G Z N' (t := x * N'.card)
        (fun u hu => le_of_lt (not_le.mp (mem_filter.mp hu).2))
      have h2 : ∑ b ∈ N', ((Z.filter (G.Adj b)).card : ℝ) ≤ ∑ b ∈ N', x ^ 2 * (A.card : ℝ) := by
        apply sum_le_sum
        intro b hb
        have : ((Z.filter (G.Adj b)).card : ℝ) ≤ (A.filter (G.Adj b)).card := by
          exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
        exact this.trans (le_of_lt (mem_filter.mp hb).2)
      rw [sum_const, nsmul_eq_mul] at h2
      have hp : 0 < x * N'.card := by positivity
      have h4 : x * N'.card * Z.card ≤ x * N'.card * (x * A.card) := by nlinarith
      exact le_of_mul_le_mul_left h4 hp
    have hYZ : (Y.card : ℝ) + Z.card = A.card := by
      exact_mod_cast card_filter_add_card_filter_not (s := A) _
    refine ⟨N', (filter_subset _ _).trans hNS, Y, (filter_subset _ _).trans hAS, ?_, hN', ?_,
      fun a ha => (mem_filter.mp ha).2⟩
    · rw [Finset.disjoint_left]
      intro b hb hbY
      exact (hAv b (filter_subset _ _ hbY)).2 (mem_filter.mp (filter_subset _ _ hb)).2
    · have hx1 : 0 ≤ 1 - x := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hA hx1, mul_nonneg hx.le hy0.le,
        mul_nonneg (mul_nonneg hx.le hy0.le) hS0, mul_le_mul_of_nonneg_right hxy hS0]
  · push_neg at hN'
    have hBN : (B.card : ℝ) + N'.card = N.card := by
      have := card_filter_add_card_filter_not (s := N)
        (fun b => ¬ ((A.filter (G.Adj b)).card : ℝ) < x ^ 2 * A.card)
      simp only [not_not] at this
      exact_mod_cast this
    refine ⟨A, hAS, B, filter_subset _ _, card_pos.mp (by exact_mod_cast hApos), hAv,
      by linarith, ?_, fun b hb => not_lt.mp (mem_filter.mp hb).2⟩
    intro a ha
    have h1 : ((B.filter (G.Adj a)).card : ℝ) ≤ (N.filter (G.Adj a)).card := by
      exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
    have h2 := (mem_filter.mp ha).2
    nlinarith [pow_pos hy0 2]

/-- (Claim 5.2.2) A comb whose apexes are non-neighbours of `v ∈ S` and whose teeth lie in
`N(v)`, inside a house-free `S`, gives a pure `(k, w/k²)`-blockade for every `2 ≤ k ≤ ℓ`
(each tooth has a complete `(k, |C i|/k²)`-blockade by 4.1, or anticonnected parts `D i` that
pairwise form pure pairs, else a house). -/
theorem pure_of_comb (G : SimpleGraph V) (S : Finset V) (hS : FreeOn house G S) {v : V}
    (hv : v ∈ S) (A B : Finset V) (hA : A ⊆ S) (hAv : ∀ a ∈ A, a ≠ v ∧ ¬ G.Adj v a)
    (hB : B ⊆ S.filter (G.Adj v)) {ℓ k : ℕ} (hk : 2 ≤ k) (hkℓ : k ≤ ℓ) {a : ℕ → V}
    {C : ℕ → Finset V} {w : ℝ} (hC : IsComb G A B a C ℓ w) :
    ∃ D, IsBlk D k (w / (k : ℝ) ^ 2) S ∧ PureBlk G D k := by
  have hBS : B ⊆ S := hB.trans (filter_subset _ _)
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  by_cases hcase : ∃ i < k, ∃ D, IsBlk D k ((C i).card / (k : ℝ) ^ 2) (C i) ∧ CompleteBlk G D k
  · obtain ⟨i, hi, D, hD, hDc⟩ := hcase
    refine ⟨D, ⟨fun j hj => (hD.sub j hj).trans ((hC.sub i (by omega)).trans hBS), hD.disj,
      fun j hj => le_trans ?_ (hD.card j hj)⟩,
      fun j hj j' hj' hne => Or.inl (hDc j hj j' hj' hne)⟩
    exact div_le_div_of_nonneg_right (hC.card i (by omega)) (by positivity)
  push_neg at hcase
  have hT : ∀ i < k, ∃ T ⊆ C i, T.Nonempty ∧ ((C i).card : ℝ) ≤ k * T.card ∧
      (Gᶜ.induce (T : Set V)).Connected := by
    intro i hi
    rcases lemma41 G (C i) k hk with h | ⟨D, hD, hDc⟩
    · exact h
    · exact absurd hDc (hcase i hi D hD)
  choose! D hDsub hDne hDcard hDconn using hT
  have hnomix : ∀ i < k, ∀ j < k, i ≠ j → ∀ u ∈ D j,
      (∀ c ∈ D i, G.Adj u c) ∨ ∀ c ∈ D i, ¬ G.Adj u c := by
    intro i hi j hj hij u hu
    by_contra hcon
    push_neg at hcon
    obtain ⟨⟨z, hz, huz⟩, ⟨w', hw', huw⟩⟩ := hcon
    obtain ⟨w₁, hw₁, z₁, hz₁, huw₁, huz₁, hwz⟩ :=
      exists_mixed_nonadj G (D i) (hDconn i hi) hw' hz huw huz
    have hiℓ : i < ℓ := by omega
    have hjℓ : j < ℓ := by omega
    have huC := hDsub j hj hu
    have hwC := hDsub i hi hw₁
    have hzC := hDsub i hi hz₁
    have hvu := (mem_filter.mp (hB (hC.sub j hjℓ huC))).2
    have hvw := (mem_filter.mp (hB (hC.sub i hiℓ hwC))).2
    have hvz := (mem_filter.mp (hB (hC.sub i hiℓ hzC))).2
    have haA := hC.apex i hiℓ
    have nva := (hAv _ haA).2
    exact not_freeOn_house G S hS hv (hA haA) (hBS (hC.sub j hjℓ huC)) (hBS (hC.sub i hiℓ hwC))
      (hBS (hC.sub i hiℓ hzC)) (hAv _ haA).1.symm (fun h => nva (h ▸ hvu))
      (fun h => Finset.disjoint_left.mp (hC.disj j hjℓ i hiℓ (Ne.symm hij)) huC (h ▸ hzC)) hwz
      hvu hvw hvz (hC.adj i hiℓ _ hwC) (hC.adj i hiℓ _ hzC) huw₁ nva
      (hC.nonadj i hiℓ j hjℓ hij u huC) huz₁
  refine ⟨D, ⟨fun i hi => ((hDsub i hi).trans (hC.sub i (by omega))).trans hBS,
    fun i hi j hj hij => disjoint_of_subset_left (hDsub i hi) (disjoint_of_subset_right
      (hDsub j hj) (hC.disj i (by omega) j (by omega) hij)), fun i hi => ?_⟩, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have h1 := hC.card i (by omega)
    have h2 := hDcard i hi
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have h0 : (0:ℝ) ≤ (D i).card := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hk1 (mul_nonneg h0 hk0.le)]
  · intro i hi j hj hij
    exact complete_or_anticomplete_of_no_mixed G (D i) (D j) (hDne i hi)
      (hnomix j hj i hi (Ne.symm hij)) (hnomix i hi j hj hij)

/-- (5.2) In a house-free set whose vertices have degree `≤ y³|S|`: either all degrees are
`≤ 2y⁴|S|`, or a pure (complete/anticomplete) blockade of `k ∈ [y^(-1/4), 1/x]` blocks of size
`|S|/k²⁶`, or disjoint `X, Y` with `|X| ≥ y⁴|S|`, `|Y| ≥ (1-4y)|S|`, `Y` `x`-sparse to `X`. Uses
the comb lemma; a vertex mixed on an anticonnected tooth gives a house. -/
theorem lemma52 (G : SimpleGraph V) (S : Finset V) (hS : FreeOn house G S) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2⁻¹ ^ 8) (hsp : MaxSparse G (y ^ 3) S)
    (hcard : (1 / y) ^ 4 ≤ (S.card : ℝ)) :
    MaxSparse G (2 * y ^ 4) S ∨
    (∃ k : ℕ, (1 / y) ^ (1 / 4 : ℝ) ≤ k ∧ (k : ℝ) ≤ 1 / x ∧
      ∃ B, IsBlk B k (S.card / (k : ℝ) ^ 26) S ∧ PureBlk G B k) ∨
    ∃ X ⊆ S, ∃ Y ⊆ S, Disjoint X Y ∧ y ^ 4 * S.card ≤ X.card ∧
      (1 - 4 * y) * S.card ≤ Y.card ∧ SparseTo G x Y X := by
  by_cases h1 : MaxSparse G (2 * y ^ 4) S
  · exact Or.inl h1
  by_cases h3 : ∃ X ⊆ S, ∃ Y ⊆ S, Disjoint X Y ∧ y ^ 4 * S.card ≤ X.card ∧
      (1 - 4 * y) * S.card ≤ Y.card ∧ SparseTo G x Y X
  · exact Or.inr (Or.inr h3)
  refine Or.inr (Or.inl ?_)
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hy1 : y ≤ 1 / 256 := by norm_num at hy; linarith
  have hS0 : (0:ℝ) ≤ S.card := by positivity
  unfold MaxSparse at h1
  push_neg at h1
  obtain ⟨v, hv, hN⟩ := h1
  obtain ⟨A, hAS, B, hB, hAne, hAv, hBc, hAB, hBA⟩ := claim521 G S hx hxy hy hsp hcard hv hN h3
  have hS1 : 1 ≤ y ^ 4 * S.card := by
    have h1 : (1 / y) ^ 4 * y ^ 4 = 1 := by field_simp
    nlinarith [pow_pos hy0 4]
  have hBpos : (0:ℝ) < B.card := by linarith
  have hx2 : x ^ 2 < 1 / 2 := by
    have := pow_le_pow_left₀ hx.le (hxy.trans hy1) 2
    norm_num at this ⊢
    linarith
  obtain ⟨A₀, hA₀, hA₀c, hcov⟩ := lemma42 G (x := x ^ 2) (by positivity) hx2 A B hAne
    (fun b hb => hBA b hb)
  have hdisj : Disjoint A₀ B := Finset.disjoint_left.mpr fun a ha hb =>
    (hAv a (hA₀ ha)).2 (mem_filter.mp (hB hb)).2
  rcases comb G A₀ B hdisj (Δ := y ^ 2 * B.card) (by positivity)
    (fun a ha => hAB a (hA₀ ha)) with hsmall | ⟨ℓ, hℓ, a, C, hC⟩
  · exfalso
    have hsq : √(B.card * (y ^ 2 * B.card)) = y * B.card := by
      rw [show (B.card : ℝ) * (y ^ 2 * B.card) = (y * B.card) ^ 2 by ring]
      exact sqrt_sq (by positivity)
    rw [hsq] at hsmall
    have := mul_le_mul_of_nonneg_right hy1 (by positivity : (0:ℝ) ≤ B.card)
    linarith
  have hℓ0 : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  -- `ℓ ≥ 1/y`: a tooth has `≥ |B|/ℓ²` and `≤ y²|B|` vertices
  have hℓy : 1 / y ≤ ℓ := by
    have h0 : 0 < ℓ := by omega
    have hc0 : ((C 0).card : ℝ) ≤ y ^ 2 * B.card := by
      have : ((C 0).card : ℝ) ≤ (B.filter (G.Adj (a 0))).card := by
        exact_mod_cast card_le_card (fun c hc => mem_filter.mpr ⟨hC.sub 0 h0 hc, hC.adj 0 h0 c hc⟩)
      exact this.trans (hAB _ (hA₀ (hC.apex 0 h0)))
    have h1 := (hC.card 0 h0).trans hc0
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : 1 ≤ y ^ 2 * (ℓ : ℝ) ^ 2 :=
      le_of_mul_le_mul_left (by linarith : (B.card : ℝ) * 1 ≤ B.card * (y ^ 2 * (ℓ : ℝ) ^ 2))
        hBpos
    rw [div_le_iff₀ hy0]
    nlinarith [mul_pos hy0 hℓ0]
  -- `ℓ ≤ 1/x²`: distinct apexes in `A₀`
  have hℓx : (ℓ : ℝ) ≤ 1 / x ^ 2 := by
    have : ℓ ≤ A₀.card := by
      have himg : (range ℓ).image a ⊆ A₀ := by
        intro b hb
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
        exact hC.apex i (mem_range.mp hi)
      have hinj : Set.InjOn a (range ℓ) := fun i hi j hj h =>
        hC.inj i (mem_range.mp hi) j (mem_range.mp hj) h
      have := card_le_card himg
      rwa [card_image_of_injOn hinj, card_range] at this
    exact (by exact_mod_cast this : (ℓ : ℝ) ≤ A₀.card).trans hA₀c
  -- `k`: the least natural number with `ℓ ≤ k⁴`
  have hex : ∃ m : ℕ, ℓ ≤ m ^ 4 := ⟨ℓ, Nat.le_self_pow (by norm_num) ℓ⟩
  obtain ⟨k, hk4, hkmin, hkℓ⟩ : ∃ k : ℕ, ℓ ≤ k ^ 4 ∧ (∀ m < k, ¬ ℓ ≤ m ^ 4) ∧ k ≤ ℓ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm,
      Nat.find_min' hex (Nat.le_self_pow (by norm_num) ℓ)⟩
  have h256 : (256:ℝ) ≤ 1 / y := by rw [le_div_iff₀ hy0]; linarith
  have hℓ256 : 256 ≤ ℓ := by exact_mod_cast h256.trans hℓy
  have hk4' : 4 ≤ k := by
    by_contra hk
    have : k ^ 4 ≤ 3 ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  have hk4r : (ℓ : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hk4
  have hkm : ((k - 1 : ℕ) : ℝ) ^ 4 < ℓ := by
    have := hkmin (k - 1) (by omega)
    exact_mod_cast not_le.mp this
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hkm
  have hky : (1 / y) ^ (1 / 4 : ℝ) ≤ k := by
    have h := Real.rpow_le_rpow (by positivity) (hℓy.trans hk4r) (by norm_num : (0:ℝ) ≤ 1 / 4)
    rwa [show ((k : ℝ) ^ 4) ^ (1 / 4 : ℝ) = k by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num] at h
  have hkx : (k : ℝ) ≤ 1 / x := by
    set t := 1 / x with ht
    have ht256 : 256 ≤ t := by rw [ht, le_div_iff₀ hx]; linarith
    have hxt : 1 / x ^ 2 = t ^ 2 := by rw [ht]; ring
    have hm4 : ((k : ℝ) - 1) ^ 4 < t ^ 2 := by linarith
    by_contra hcon
    push_neg at hcon
    have h1 : t - 1 < (k : ℝ) - 1 := by linarith
    have h2 : (t - 1) ^ 2 < ((k : ℝ) - 1) ^ 2 :=
      pow_lt_pow_left₀ h1 (by linarith) (by norm_num)
    have h256t : 256 * t ≤ t * t := mul_le_mul_of_nonneg_right ht256 (by linarith)
    have h3 : t ≤ (t - 1) ^ 2 := by nlinarith
    have h4 : t ^ 2 < (((k : ℝ) - 1) ^ 2) ^ 2 :=
      pow_lt_pow_left₀ (h3.trans_lt h2) (by linarith) (by norm_num)
    have h5 : (((k : ℝ) - 1) ^ 2) ^ 2 = ((k : ℝ) - 1) ^ 4 := by ring
    linarith
  obtain ⟨D, hD, hDp⟩ := pure_of_comb G S hS hv A₀ B (hA₀.trans hAS)
    (fun a ha => hAv a (hA₀ ha)) hB (by omega) hkℓ hC
  refine ⟨k, hky, hkx, D, ⟨hD.sub, hD.disj, fun i hi => le_trans ?_ (hD.card i hi)⟩, hDp⟩
  -- `|S|/k²⁶ ≤ |B|/(ℓ² k²)`: `|B| ≥ y⁴|S| ≥ |S|/k¹⁶` and `ℓ² ≤ k⁸`
  have hk0 : (0:ℝ) < k := by positivity
  have hyk : 1 ≤ y * (k : ℝ) ^ 4 := by
    have := hℓy.trans hk4r
    rw [div_le_iff₀ hy0] at this
    linarith
  have hyk16 : 1 ≤ y ^ 4 * (k : ℝ) ^ 16 := by
    have := one_le_pow₀ (n := 4) hyk
    calc (1:ℝ) ≤ (y * (k : ℝ) ^ 4) ^ 4 := this
      _ = y ^ 4 * (k : ℝ) ^ 16 := by ring
  have hSB : (S.card : ℝ) ≤ B.card * (k : ℝ) ^ 16 := by
    have h1 := mul_le_mul_of_nonneg_left hyk16 hS0
    have h2 := mul_le_mul_of_nonneg_right hBc (by positivity : (0:ℝ) ≤ (k : ℝ) ^ 16)
    linarith
  have hℓk : (ℓ : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := by
    calc (ℓ : ℝ) ^ 2 ≤ ((k : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ hℓ0.le hk4r 2
      _ = (k : ℝ) ^ 8 := by ring
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (S.card : ℝ) * ((ℓ : ℝ) ^ 2 * (k : ℝ) ^ 2)
      ≤ (B.card * (k : ℝ) ^ 16) * ((k : ℝ) ^ 8 * (k : ℝ) ^ 2) := by
        apply mul_le_mul hSB (mul_le_mul_of_nonneg_right hℓk (by positivity)) (by positivity)
          (by positivity)
    _ = B.card * (k : ℝ) ^ 26 := by ring

/-! ### Section 4: 5.3, 5.4, 5.5 -/

/-- A blockade inside `T ⊆ S` is a blockade inside `S`, and a smaller width also works. To move
a blockade found in a subset to the whole set. -/
theorem IsBlk.mono {B : ℕ → Finset V} {k : ℕ} {w w' : ℝ} {T S : Finset V} (h : IsBlk B k w T)
    (hTS : T ⊆ S) (hw : w' ≤ w) : IsBlk B k w' S :=
  ⟨fun i hi => (h.sub i hi).trans hTS, h.disj, fun i hi => hw.trans (h.card i hi)⟩

/-- Max-degree sparseness passes to a subset `T ⊆ S` with `ε |S| ≤ ε' |T|`. -/
theorem MaxSparse.sub {G : SimpleGraph V} {ε ε' : ℝ} {S T : Finset V} (h : MaxSparse G ε S)
    (hTS : T ⊆ S) (hw : ε * S.card ≤ ε' * T.card) : MaxSparse G ε' T := by
  intro v hv
  have h1 : ((T.filter (G.Adj v)).card : ℝ) ≤ (S.filter (G.Adj v)).card := by
    exact_mod_cast card_le_card (filter_subset_filter _ hTS)
  exact h1.trans ((h v (hTS hv)).trans hw)

/-- `k ≥ (1/y)^(1/4)` gives `y k⁴ ≥ 1`. -/
theorem one_le_mul_pow_four {y : ℝ} {k : ℕ} (hy : 0 < y) (hk : (1 / y) ^ (1 / 4 : ℝ) ≤ k) :
    1 ≤ y * (k : ℝ) ^ 4 := by
  have h := pow_le_pow_left₀ (by positivity) hk 4
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
  norm_num at h
  rw [inv_le_iff_one_le_mul₀ hy] at h
  linarith

/-- `(1 - 4y)^n ≥ 2⁻⁸` when `y ≤ 2⁻⁸` and `n y ≤ 1` (the geometric shrinking of the last block in
a chain of at most `1/y` steps; via `(1-4y)⁻¹ ≤ 1 + 5y ≤ exp (5y)` and `exp 5 ≤ 2⁸`). -/
theorem two_inv_pow_le_one_sub_pow {y : ℝ} (hy0 : 0 < y) (hy : y ≤ 2⁻¹ ^ 8) (n : ℕ)
    (hn : (n : ℝ) * y ≤ 1) : (2:ℝ)⁻¹ ^ 8 ≤ (1 - 4 * y) ^ n := by
  have hy' : y ≤ 1 / 256 := by norm_num at hy; linarith
  have h1 : 0 < 1 - 4 * y := by linarith
  have h2 : 1 ≤ (1 - 4 * y) * exp (5 * y) := by
    have := add_one_le_exp (5 * y)
    calc (1:ℝ) ≤ (1 - 4 * y) * (5 * y + 1) := by nlinarith
      _ ≤ (1 - 4 * y) * exp (5 * y) := mul_le_mul_of_nonneg_left this h1.le
  have h4 : 1 ≤ (1 - 4 * y) ^ n * exp (n * (5 * y)) := by
    have := one_le_pow₀ (n := n) h2
    rwa [mul_pow, ← Real.exp_nat_mul] at this
  have h5 : exp (n * (5 * y)) ≤ exp 5 := exp_le_exp.mpr (by nlinarith)
  have h6 : exp 5 ≤ 256 := by
    have he := Real.exp_one_lt_d9
    have : exp 5 = exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc exp 1 ^ 5 ≤ (2.7182818286 : ℝ) ^ 5 := pow_le_pow_left₀ (exp_pos 1).le he.le 5
      _ ≤ 256 := by norm_num
  have h7 : 0 ≤ (1 - 4 * y) ^ n := by positivity
  have h8 : 1 ≤ (1 - 4 * y) ^ n * 256 :=
    h4.trans (mul_le_mul_of_nonneg_left (h5.trans h6) h7)
  norm_num
  linarith

/-- (5.3) Iterating 5.2 along a chain in a house-free sparse set: a large subset with smaller
max degree `2y⁴`, or a pure blockade, or an `x`-sparse blockade of `≥ 1/y` blocks of size
`y⁶|S|`. -/
theorem lemma53 (G : SimpleGraph V) (S : Finset V) (hS : FreeOn house G S) {x y : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 2⁻¹ ^ 8) (hsp : MaxSparse G ((2:ℝ)⁻¹ ^ 8 * y ^ 3) S)
    (hcard : (1 / y) ^ 6 ≤ (S.card : ℝ)) :
    (∃ T ⊆ S, (2:ℝ)⁻¹ ^ 8 * S.card ≤ T.card ∧ MaxSparse G (2 * y ^ 4) T) ∨
    (∃ k : ℕ, (1 / y) ^ (1 / 4 : ℝ) ≤ k ∧ (k : ℝ) ≤ 1 / x ∧
      ∃ B, IsBlk B k (S.card / (k : ℝ) ^ 30) S ∧ PureBlk G B k) ∨
    ∃ k : ℕ, 1 / y ≤ k ∧ ∃ B, IsBlk B k (y ^ 6 * S.card) S ∧ SparseBlk G x B k := by
  set c : ℝ := (2:ℝ)⁻¹ ^ 8 with hc
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hc0 : 0 < c := by positivity
  have hy2 : y ^ 2 ≤ c := by
    have : y ≤ 1 := by rw [hc] at hy; norm_num at hy; linarith
    nlinarith
  have hS0 : (0:ℝ) ≤ S.card := by positivity
  -- a maximal chain: `B 0, …, B (n-1)` of size `≥ y⁶|S|`, the last `B n` of size `≥ (1-4y)ⁿ|S|`
  let P : ℕ → Prop := fun n => ∃ B : ℕ → Finset V, (∀ i ≤ n, B i ⊆ S) ∧
    (∀ i ≤ n, ∀ j ≤ n, i ≠ j → Disjoint (B i) (B j)) ∧ (∀ i < n, y ^ 6 * S.card ≤ (B i).card) ∧
    (1 - 4 * y) ^ n * S.card ≤ (B n).card ∧
    (∀ i j, i < j → j ≤ n → SparseTo G x (B j) (B i))
  set N := ⌈1 / y⌉₊ with hN
  have hP : ∀ n ≤ N, P n := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun _ => S, fun _ _ => subset_refl _, fun i hi j hj hij => by omega,
        fun i hi => by omega, by simp, fun i j hij hj => by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨B, hsub, hdisj, hcB, hlast, hspB⟩ := ih (by omega)
      have hny : (n : ℝ) * y ≤ 1 := by
        have : (n : ℝ) < 1 / y := Nat.lt_ceil.mp (by omega)
        rw [lt_div_iff₀ hy0] at this
        linarith
      have hBn : c * S.card ≤ (B n).card :=
        (mul_le_mul_of_nonneg_right (two_inv_pow_le_one_sub_pow hy0 hy n hny) hS0).trans hlast
      have hsub_n := hsub n le_rfl
      have hspn : MaxSparse G (y ^ 3) (B n) := hsp.sub hsub_n (by
        calc c * y ^ 3 * S.card = y ^ 3 * (c * S.card) := by ring
          _ ≤ y ^ 3 * (B n).card := mul_le_mul_of_nonneg_left hBn (by positivity))
      have hcn : (1 / y) ^ 4 ≤ ((B n).card : ℝ) := by
        have h6 : (1 / y) ^ 4 ≤ c * (1 / y) ^ 6 := by
          have : c * (1 / y) ^ 6 = (1 / y) ^ 4 * (c / y ^ 2) := by field_simp
          rw [this]
          apply le_mul_of_one_le_right (by positivity)
          rw [le_div_iff₀ (by positivity)]
          linarith
        exact h6.trans ((mul_le_mul_of_nonneg_left hcard hc0.le).trans hBn)
      rcases lemma52 G (B n) (hS.mono hsub_n) hx hxy hy hspn hcn with ha | hb |
          ⟨X, hX, Y, hY, hXY, hXc, hYc, hYX⟩
      · exact absurd ⟨B n, hsub_n, hBn, ha⟩ h1
      · obtain ⟨k, hk1, hk2, D, hD, hDp⟩ := hb
        refine absurd ⟨k, hk1, hk2, D, hD.mono hsub_n ?_, hDp⟩ h2
        have hyk := one_le_mul_pow_four hy0 hk1
        have hk0 : (0:ℝ) < k := by
          rcases Nat.eq_zero_or_pos k with h | h
          · simp [h] at hyk; linarith
          · exact_mod_cast h
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hcy : (1:ℝ) ≤ c / y := by rw [le_div_iff₀ hy0]; linarith
        have hp : 1 ≤ (y * (k : ℝ) ^ 4) * (c / y) := one_le_mul_of_one_le_of_one_le hyk hcy
        calc (S.card : ℝ) * (k : ℝ) ^ 26
            ≤ ((y * (k : ℝ) ^ 4) * (c / y)) * ((S.card : ℝ) * (k : ℝ) ^ 26) :=
              le_mul_of_one_le_left (by positivity) hp
          _ = (c * S.card) * (k : ℝ) ^ 30 := by field_simp
          _ ≤ (B n).card * (k : ℝ) ^ 30 := mul_le_mul_of_nonneg_right hBn (by positivity)
      · refine ⟨fun i => if i < n then B i else if i = n then X else Y, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          by_cases h : i < n
          · simp only [h, if_true]; exact hsub i h.le
          · by_cases h' : i = n
            · dsimp only; rw [if_neg h, if_pos h']; exact hX.trans hsub_n
            · dsimp only; rw [if_neg h, if_neg h']; exact hY.trans hsub_n
        · have key : ∀ i ≤ n + 1, ∀ j ≤ n + 1, i < j →
              Disjoint (if i < n then B i else if i = n then X else Y)
                (if j < n then B j else if j = n then X else Y) := by
            intro i hi j hj hij
            by_cases h : j < n
            · simp only [show i < n by omega, h, if_true]
              exact hdisj i (by omega) j (by omega) (by omega)
            · by_cases hi' : i < n
              · simp only [hi', h, if_true, if_false]
                have hd := hdisj i (by omega) n le_rfl (by omega)
                split_ifs
                · exact hd.mono_right hX
                · exact hd.mono_right hY
              · rw [if_neg hi', if_neg h, if_pos (show i = n by omega),
                  if_neg (show j ≠ n by omega)]
                exact hXY
          intro i hi j hj hij
          rcases lt_or_gt_of_ne hij with h | h
          · exact key i hi j hj h
          · exact (key j hj i hi h).symm
        · intro i hi
          by_cases h : i < n
          · simp only [h, if_true]; exact hcB i h
          · dsimp only; rw [if_neg h, if_pos (show i = n by omega)]
            calc y ^ 6 * S.card = y ^ 4 * (y ^ 2 * S.card) := by ring
              _ ≤ y ^ 4 * (c * S.card) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy2 hS0) (by positivity)
              _ ≤ y ^ 4 * (B n).card := mul_le_mul_of_nonneg_left hBn (by positivity)
              _ ≤ X.card := hXc
        · simp only [show ¬ n + 1 < n by omega, show n + 1 ≠ n by omega, if_false]
          have h4 : 0 ≤ 1 - 4 * y := by rw [hc] at hy; norm_num at hy; linarith
          calc (1 - 4 * y) ^ (n + 1) * S.card = (1 - 4 * y) * ((1 - 4 * y) ^ n * S.card) := by
                ring
            _ ≤ (1 - 4 * y) * (B n).card := mul_le_mul_of_nonneg_left hlast h4
            _ ≤ Y.card := hYc
        · intro i j hij hj
          by_cases h : j < n
          · simp only [show i < n by omega, h, if_true]; exact hspB i j hij (by omega)
          · by_cases hi' : i < n
            · simp only [hi', h, if_true, if_false]
              have hs := hspB i n hi' le_rfl
              split_ifs
              · exact fun a ha => hs a (hX ha)
              · exact fun a ha => hs a (hY ha)
            · dsimp only
              rw [if_neg hi', if_neg h, if_pos (show i = n by omega),
                if_neg (show j ≠ n by omega)]
              exact hYX
  obtain ⟨B, hsub, hdisj, hcB, -, hspB⟩ := hP N le_rfl
  exact h3 ⟨N, Nat.le_ceil _, B, ⟨fun i hi => hsub i hi.le, fun i hi j hj => hdisj i hi.le j hj.le,
    hcB⟩, fun i hi j hj hij => hspB i j hij hj.le⟩

/-- Cutting a set `F` with `x|F| ≥ 4` into `⌈1/x⌉` disjoint blocks of size `≥ x|F|/4` (a blockade
indexed by `ℕ`, from the memo's `exists_disjoint_parts`). To build a long blockade out of one big
set. -/
theorem exists_equal_blocks (F : Finset V) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hF : 4 ≤ x * F.card) : ∃ B : ℕ → Finset V, IsBlk B ⌈1 / x⌉₊ (x * F.card / 4) F := by
  set k := ⌈1 / x⌉₊ with hk
  have hk0 : 0 < k := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨W, hWd, hWs, hWc⟩ := exists_disjoint_parts F (F.card / k) k (Nat.mul_div_le _ _)
  refine ⟨fun i => if h : i < k then W ⟨i, h⟩ else ∅, fun i hi => ?_, fun i hi j hj hij => ?_,
    fun i hi => ?_⟩
  · simp only [hi, dif_pos]; exact hWs _
  · simp only [hi, hj, dif_pos]; exact hWd _ _ (fun h => hij (Fin.mk.inj_iff.mp h))
  · simp only [hi, dif_pos, hWc]
    have h1 : F.card < k * (F.card / k + 1) := Nat.lt_mul_div_succ _ hk0
    have h1' : (F.card : ℝ) < k * (((F.card / k : ℕ) : ℝ) + 1) := by exact_mod_cast h1
    have h2 : (k : ℝ) ≤ 2 / x := by
      have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 1 / x by positivity)
      have h3 : (1:ℝ) ≤ 1 / x := by rw [le_div_iff₀ hx]; linarith
      rw [← hk] at this
      have : 1 / x + 1 ≤ 2 / x := by rw [div_add_one hx.ne', div_le_div_iff_of_pos_right hx]; linarith
      linarith
    have h4 : (F.card : ℝ) < 2 / x * (((F.card / k : ℕ) : ℝ) + 1) :=
      lt_of_lt_of_le h1' (mul_le_mul_of_nonneg_right h2 (by positivity))
    have h5 : x * F.card < 2 * (((F.card / k : ℕ) : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left h4 hx
      rwa [← mul_assoc, mul_div_cancel₀ _ hx.ne'] at this
    linarith

/-- (5.4) A sparse house-free set has a pure blockade of `k ≥ 2⁸` blocks (`k ≤ 1/x`) or an
`x`-sparse blockade of `≥ 1/y` blocks of size `y⁷|S|` for some `y ∈ [x, 2^-40]`. -/
theorem lemma54 (G : SimpleGraph V) (S : Finset V) (hS : FreeOn house G S) {x : ℝ}
    (hx : 0 < x) (hx5 : x < (2⁻¹ ^ 8) ^ 5) (hsp : MaxSparse G (((2:ℝ)⁻¹ ^ 8) ^ 16) S)
    (hcard : (1 / x) ^ 7 ≤ (S.card : ℝ)) :
    (∃ k : ℕ, 2 ^ 8 ≤ (k : ℝ) ∧ (k : ℝ) ≤ 1 / x ∧
      ∃ B, IsBlk B k (S.card / (k : ℝ) ^ 34) S ∧ PureBlk G B k) ∨
    ∃ y, x ≤ y ∧ y ≤ (2⁻¹ ^ 8) ^ 5 ∧
      ∃ k : ℕ, 1 / y ≤ k ∧ ∃ B, IsBlk B k (y ^ 7 * S.card) S ∧ SparseBlk G x B k := by
  set c : ℝ := (2:ℝ)⁻¹ ^ 8 with hc
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hc256 : c * 256 = 1 := by rw [hc]; norm_num
  have hc0 : 0 < c := by positivity
  have hS0 : (0:ℝ) ≤ S.card := by positivity
  have hc5 : c ^ 5 ≤ c / 4 := by
    have : c ^ 4 ≤ 1 / 4 := by rw [hc]; norm_num
    nlinarith [pow_pos hc0 4]
  have hx1 : x ≤ 1 := by
    have : c ^ 5 ≤ 1 := by rw [hc]; norm_num
    linarith
  have hxc4 : x ≤ c / 4 := le_trans hx5.le hc5
  have hc1 : c ≤ 1 := by rw [hc]; norm_num
  have hc5c : c ^ 5 ≤ c := hc5.trans (by linarith)
  have hx5' : x ^ 5 ≤ c / 4 := (pow_le_of_le_one hx.le hx1 (by norm_num)).trans hxc4
  have hxS : 1 ≤ x ^ 7 * S.card := by
    have h := mul_le_mul_of_nonneg_left hcard (by positivity : (0:ℝ) ≤ x ^ 7)
    rwa [show x ^ 7 * (1 / x) ^ 7 = 1 by field_simp] at h
  let Q : ℝ → Prop := fun y => ∃ F ⊆ S, MaxSparse G (c * y ^ 3) F ∧ y * S.card ≤ F.card
  -- (step 2) `y < x`: cut `F` into `⌈1/x⌉` equal blocks
  have step2 : ∀ y, c * x ≤ y → y < x → Q y → False := by
    rintro y hy1 hy2 ⟨F, hF, hFsp, hFc⟩
    have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy1
    have hcxF : c * x * S.card ≤ F.card :=
      (mul_le_mul_of_nonneg_right hy1 hS0).trans hFc
    have hxF : 4 ≤ x * F.card := by
      have h6 : c ≤ x ^ 6 * F.card := by
        have := mul_le_mul_of_nonneg_left hcxF (by positivity : (0:ℝ) ≤ x ^ 6)
        nlinarith
      nlinarith [pow_pos hx 5]
    obtain ⟨B, hB⟩ := exists_equal_blocks F hx hx1 hxF
    refine h2 ⟨x, le_rfl, by linarith, ⌈1 / x⌉₊, Nat.le_ceil _, B, hB.mono hF ?_, ?_⟩
    · have : x ^ 7 * S.card ≤ x * (c * x * S.card) / 4 := by
        have := mul_le_mul_of_nonneg_right hx5' (by positivity : (0:ℝ) ≤ x ^ 2 * S.card)
        nlinarith
      exact this.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcxF hx.le)
        (by norm_num))
    · intro i hi j hj hij a ha
      have haF : a ∈ F := hB.sub j hj ha
      have h3 : (((B i).filter (G.Adj a)).card : ℝ) ≤ (F.filter (G.Adj a)).card := by
        exact_mod_cast card_le_card (filter_subset_filter _ (hB.sub i hi))
      have h4 := hFsp a haF
      have hcy : c * y ^ 3 ≤ x ^ 3 := by
        have : y ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hy0.le hy2.le 3
        have : c ≤ 1 := by rw [hc]; norm_num
        nlinarith [pow_pos hy0 3]
      have h5 := hB.card i hi
      have hF0 : (0:ℝ) ≤ F.card := by positivity
      have hx4 : x ≤ 1 / 4 := by linarith
      calc (((B i).filter (G.Adj a)).card : ℝ) ≤ c * y ^ 3 * F.card := h3.trans h4
        _ ≤ x ^ 3 * F.card := mul_le_mul_of_nonneg_right hcy hF0
        _ ≤ x * (x * F.card / 4) := by nlinarith [mul_nonneg (sq_nonneg x) hF0]
        _ ≤ x * (B i).card := mul_le_mul_of_nonneg_left h5 hx.le
  -- (step 3) `y ≥ x`: 5.3 on `F`, descending in `y` by factors of `c`
  have key : ∀ m : ℕ, ∀ y, c * x ≤ y → y ≤ c ^ 5 → y < x * 256 ^ m → Q y → False := by
    intro m
    induction m with
    | zero =>
      intro y hy1 hy2 hy3 hQ
      exact step2 y hy1 (by simpa using hy3) hQ
    | succ m ih =>
      intro y hy1 hy2 hy3 hQ
      by_cases hyx : y < x
      · exact step2 y hy1 hyx hQ
      push_neg at hyx
      obtain ⟨F, hF, hFsp, hFc⟩ := hQ
      have hy0 : 0 < y := lt_of_lt_of_le hx hyx
      have hyc : y ≤ c := hy2.trans hc5c
      have hcardF : (1 / y) ^ 6 ≤ (F.card : ℝ) := by
        have h1' : (1 / y) ^ 6 ≤ (1 / x) ^ 6 :=
          pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hx hyx) 6
        have h2' : (1 / x) ^ 6 ≤ y * S.card := by
          have : (1 / x) ^ 6 = x * (1 / x) ^ 7 := by field_simp
          rw [this]
          exact mul_le_mul hyx hcard (by positivity) hy0.le
        linarith
      rcases lemma53 G F (hS.mono hF) hx hyx hyc hFsp hcardF with ⟨T, hT, hTc, hTsp⟩ |
          ⟨k, hk1, hk2, D, hD, hDp⟩ | ⟨k, hk, D, hD, hDsp⟩
      · refine ih (c * y) (mul_le_mul_of_nonneg_left hyx hc0.le) ?_ ?_
          ⟨T, hT.trans hF, hTsp.sub subset_rfl ?_, ?_⟩
        · nlinarith
        · have : y < x * 256 ^ m * 256 := by rwa [pow_succ, ← mul_assoc] at hy3
          nlinarith
        · have hT0 : (0:ℝ) ≤ T.card := by positivity
          have : 2 * y ^ 4 ≤ c * (c * y) ^ 3 := by
            have h2y : 2 * y ≤ c ^ 4 := by
              have : 2 * c ^ 5 ≤ c ^ 4 := by
                have : c ≤ 1 / 2 := by rw [hc]; norm_num
                nlinarith [pow_pos hc0 4]
              linarith
            have : c * (c * y) ^ 3 = c ^ 4 * y ^ 3 := by ring
            rw [this]
            nlinarith [pow_pos hy0 3]
          exact mul_le_mul_of_nonneg_right this hT0
        · calc c * y * S.card = c * (y * S.card) := by ring
            _ ≤ c * F.card := mul_le_mul_of_nonneg_left hFc hc0.le
            _ ≤ T.card := hTc
      · have hyk := one_le_mul_pow_four hy0 hk1
        have hk0 : (0:ℝ) < k := by
          rcases Nat.eq_zero_or_pos k with h | h
          · simp [h] at hyk; linarith
          · exact_mod_cast h
        refine h1 ⟨k, ?_, hk2, D, hD.mono hF ?_, hDp⟩
        · by_contra hk8
          push_neg at hk8
          have : (k : ℝ) ^ 4 ≤ (2 ^ 8) ^ 4 := pow_le_pow_left₀ hk0.le hk8.le 4
          have : y * (k : ℝ) ^ 4 ≤ c ^ 5 * (2 ^ 8) ^ 4 :=
            mul_le_mul hy2 this (by positivity) (by positivity)
          have : c ^ 5 * ((2:ℝ) ^ 8) ^ 4 < 1 := by rw [hc]; norm_num
          linarith
        · rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc (S.card : ℝ) * (k : ℝ) ^ 30 ≤ (y * (k : ℝ) ^ 4) * (S.card * (k : ℝ) ^ 30) :=
                le_mul_of_one_le_left (by positivity) hyk
            _ = (y * S.card) * (k : ℝ) ^ 34 := by ring
            _ ≤ F.card * (k : ℝ) ^ 34 := mul_le_mul_of_nonneg_right hFc (by positivity)
      · refine h2 ⟨y, hyx, hy2, k, hk, D, hD.mono hF ?_, hDsp⟩
        calc y ^ 7 * S.card = y ^ 6 * (y * S.card) := by ring
          _ ≤ y ^ 6 * F.card := mul_le_mul_of_nonneg_left hFc (by positivity)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (c ^ 5 / x) (by norm_num : (1:ℝ) < 256)
  refine key (m + 1) (c ^ 5) ?_ le_rfl ?_ ⟨S, subset_rfl, ?_, ?_⟩
  · have : c * x ≤ c * c ^ 5 := mul_le_mul_of_nonneg_left hx5.le hc0.le
    have : c * c ^ 5 ≤ c ^ 5 := by nlinarith [pow_pos hc0 5]
    linarith
  · rw [div_lt_iff₀ hx] at hm
    have : (256:ℝ) ^ m ≤ 256 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  · rwa [show c * (c ^ 5) ^ 3 = c ^ 16 by ring]
  · have : c ^ 5 ≤ 1 := by rw [hc]; norm_num
    nlinarith

/-- A pair `A, B` anticomplete in `Gᶜ` (disjoint) is a pure blockade of length 2 in `G` (complete).
To turn 4.4 applied to the complement into a blockade. -/
theorem pureBlk_two_of_anticomplete_compl (G : SimpleGraph V) (S A B : Finset V) (hA : A ⊆ S)
    (hB : B ⊆ S) (hAB : Disjoint A B) (hanti : Anticomplete Gᶜ A B) {w : ℝ}
    (hwA : w ≤ A.card) (hwB : w ≤ B.card) :
    IsBlk (fun i => if i = 0 then A else B) 2 w S ∧
      PureBlk G (fun i => if i = 0 then A else B) 2 := by
  have hc : Complete G A B := by
    intro a ha b hb
    by_contra h
    exact hanti a ha b hb ((compl_adj G a b).mpr
      ⟨fun hab => Finset.disjoint_left.mp hAB ha (hab ▸ hb), h⟩)
  refine ⟨⟨fun i hi => ?_, fun i hi j hj hij => ?_, fun i hi => ?_⟩, fun i hi j hj hij => ?_⟩
  · split_ifs; exacts [hA, hB]
  · interval_cases i <;> interval_cases j <;> simp at hij ⊢
    · exact hAB
    · exact hAB.symm
  · split_ifs; exacts [hwA, hwB]
  · left
    interval_cases i <;> interval_cases j <;> simp at hij ⊢
    · exact hc
    · exact fun b hb a ha => (hc a ha b hb).symm

/-- (5.5 = 5.1) A pure or `x`-sparse blockade in every large house-free set. -/
theorem lemma55 : ∃ d : ℕ, 40 ≤ d ∧ ∀ {x : ℝ}, 0 < x → x < 2⁻¹ ^ d →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V),
      FreeOn house G S → (1 / x) ^ d ≤ (S.card : ℝ) →
      ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ 1 / x ∧ ∃ B, IsBlk B k (S.card / (k : ℝ) ^ d) S ∧
        (PureBlk G B k ∨ SparseBlk G x B k) := by
  set c : ℝ := (2:ℝ)⁻¹ ^ 8 with hc
  have hξ : (0:ℝ) < c ^ 16 := by positivity
  have hξ2 : c ^ 16 < 1 / 2 := by rw [hc]; norm_num
  obtain ⟨δ, hδ, hR⟩ := rodl house (c ^ 16) hξ hξ2
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (128 / δ) (by norm_num : (1:ℝ) < 2)
  have hδN : 128 ≤ δ * 2 ^ N := by rw [div_lt_iff₀ hδ] at hN; linarith
  refine ⟨N + 40, by omega, ?_⟩
  intro x hx hxd V _ _ G S hS hcard
  set u : ℝ := 1 / x with hu
  have hu0 : 0 < u := by positivity
  have hu2 : (2:ℝ) ^ (N + 40) ≤ u := by
    rw [hu, le_div_iff₀ hx]
    have : (2:ℝ) ^ (N + 40) * 2⁻¹ ^ (N + 40) = 1 := by
      rw [← mul_pow]; norm_num
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) (N + 40)]
  have h2u : (2:ℝ) ≤ u := le_trans (by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (N + 40) := pow_le_pow_right₀ (by norm_num) (by omega)) hu2
  have hS0 : (0:ℝ) ≤ S.card := by positivity
  obtain ⟨T, hTS, hTc, hRT⟩ := hR G S hS
  -- `δ |S| ≥ 128 · u^7 · 2^33`, the size every case needs
  have hpow : ∀ m : ℕ, (2:ℝ) ^ m ≤ u ^ m := fun m => pow_le_pow_left₀ (by norm_num) h2u m
  have hT7 : 2 ^ 33 * (128 * u ^ 7) ≤ (T.card : ℝ) := by
    have h1 : u ^ (N + 40) = u ^ 7 * u ^ N * u ^ 33 := by ring
    have h2 : δ * S.card ≥ δ * (u ^ 7 * u ^ N * u ^ 33) := by
      rw [← h1]; exact mul_le_mul_of_nonneg_left hcard hδ.le
    have h3 : δ * (u ^ 7 * 2 ^ N * 2 ^ 33) ≤ δ * (u ^ 7 * u ^ N * u ^ 33) := by
      apply mul_le_mul_of_nonneg_left _ hδ.le
      apply mul_le_mul (mul_le_mul_of_nonneg_left (hpow N) (by positivity)) (hpow 33)
        (by positivity) (by positivity)
    have h4 : 2 ^ 33 * (128 * u ^ 7) ≤ δ * (u ^ 7 * 2 ^ N * 2 ^ 33) := by
      have := mul_le_mul_of_nonneg_left hδN (by positivity : (0:ℝ) ≤ u ^ 7 * 2 ^ 33)
      nlinarith
    linarith
  have hu7 : (1:ℝ) ≤ u ^ 7 := one_le_pow₀ (by linarith)
  rcases hRT with hsp | hsp
  · -- `G[T]` sparse: 5.4
    have hx5 : x < (2⁻¹ ^ 8) ^ 5 := by
      calc x < 2⁻¹ ^ (N + 40) := hxd
        _ ≤ 2⁻¹ ^ 40 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = (2⁻¹ ^ 8) ^ 5 := by rw [← pow_mul]
    have hcT : (1 / x) ^ 7 ≤ (T.card : ℝ) := by
      rw [← hu]; nlinarith
    rcases lemma54 G T (hS.mono hTS) hx hx5 hsp hcT with ⟨k, hk8, hkx, B, hB, hBp⟩ |
        ⟨y, hxy, hyc, k, hk, B, hB, hBsp⟩
    · have hk2 : (2:ℝ) ≤ k := le_trans (by norm_num) hk8
      refine ⟨k, by exact_mod_cast hk2, hkx, B, hB.mono hTS ?_, Or.inl hBp⟩
      have hk0 : (0:ℝ) < k := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hkN : (2:ℝ) ^ N ≤ (k : ℝ) ^ (N + 6) :=
        (pow_le_pow_left₀ (by norm_num) hk2 N).trans
          (pow_le_pow_right₀ (by linarith) (by omega))
      have hδk : 1 ≤ δ * (k : ℝ) ^ (N + 6) := by nlinarith
      calc (S.card : ℝ) * (k : ℝ) ^ 34 ≤ (δ * (k : ℝ) ^ (N + 6)) * (S.card * (k : ℝ) ^ 34) :=
            le_mul_of_one_le_left (by positivity) hδk
        _ = (δ * S.card) * (k : ℝ) ^ (N + 40) := by ring
        _ ≤ T.card * (k : ℝ) ^ (N + 40) := mul_le_mul_of_nonneg_right hTc (by positivity)
    · have hy0 : 0 < y := lt_of_lt_of_le hx hxy
      set k' := ⌊1 / y⌋₊ with hk'
      have hy40 : (2:ℝ) ^ 40 ≤ 1 / y := by
        rw [le_div_iff₀ hy0]
        have : (2:ℝ) ^ 40 * (2⁻¹ ^ 8) ^ 5 = 1 := by norm_num
        nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) 40]
      have hk'2 : 2 ≤ k' := Nat.le_floor (by
        push_cast
        exact le_trans (by norm_num) hy40)
      have hk'y : (k' : ℝ) ≤ 1 / y := Nat.floor_le (by positivity)
      have hk'k : k' ≤ k := by exact_mod_cast hk'y.trans hk
      have hk'1 : 1 / y < k' + 1 := Nat.lt_floor_add_one _
      have hk'0 : (0:ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
      refine ⟨k', hk'2, hk'y.trans (one_div_le_one_div_of_le hx hxy), B,
        ⟨fun i hi => (hB.sub i (by omega)).trans hTS, fun i hi j hj => hB.disj i (by omega) j (by omega),
          fun i hi => le_trans ?_ (hB.card i (by omega))⟩,
        Or.inr fun i hi j hj => hBsp i (by omega) j (by omega)⟩
      -- `|S| / k'^d ≤ y⁷ |T|`: `2 y k' ≥ 1` and `δ k'^(N+33) ≥ 2^7`
      have hyk : 1 ≤ 2 * y * k' := by
        rw [div_lt_iff₀ hy0] at hk'1
        nlinarith
      have hyk7 : 1 ≤ (2 * y * k') ^ 7 := one_le_pow₀ hyk
      have hk'2r : (2:ℝ) ≤ k' := by exact_mod_cast hk'2
      have hkN : (2:ℝ) ^ (N + 33) ≤ (k' : ℝ) ^ (N + 33) := pow_le_pow_left₀ (by norm_num) hk'2r _
      have h2N : (2:ℝ) ^ (N + 33) = 2 ^ N * 2 ^ 33 := pow_add _ _ _
      have hδk : (2:ℝ) ^ 7 ≤ δ * (k' : ℝ) ^ (N + 33) := by
        have : (2:ℝ) ^ 7 ≤ δ * 2 ^ (N + 33) := by rw [h2N]; nlinarith
        exact this.trans (mul_le_mul_of_nonneg_left hkN hδ.le)
      rw [div_le_iff₀ (by positivity)]
      calc (S.card : ℝ) ≤ (2 * y * k') ^ 7 * (δ * (k' : ℝ) ^ (N + 33) / 2 ^ 7) * S.card := by
            have : 1 ≤ δ * (k' : ℝ) ^ (N + 33) / 2 ^ 7 := by rw [le_div_iff₀ (by norm_num)]; linarith
            have := one_le_mul_of_one_le_of_one_le hyk7 this
            nlinarith
        _ = y ^ 7 * (δ * S.card) * (k' : ℝ) ^ (N + 40) := by ring
        _ ≤ y ^ 7 * T.card * (k' : ℝ) ^ (N + 40) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hTc (by positivity)
  · -- `Gᶜ[T]` sparse: 4.4 on the complement gives a complete pair
    have hP5 : FreeOn (pathGraph 5) Gᶜ T := by
      have := (freeOn_compl (H := house) (G := G) (S := S)).mpr hS
      simpa [house] using this.mono hTS
    have h2T : 2 ≤ T.card := by
      have : (2:ℝ) ≤ T.card := by nlinarith
      exact_mod_cast this
    have hsp32 : MaxSparse Gᶜ (1 / 32) T := hsp.sub subset_rfl (by
      have : c ^ 16 ≤ 1 / 32 := by rw [hc]; norm_num
      exact mul_le_mul_of_nonneg_right this (by positivity))
    obtain ⟨A, hA, B, hB, hAB, hAc, hBc, hanti⟩ := lemma44 Gᶜ T hP5 h2T hsp32
    have hw : (S.card : ℝ) / ((2:ℕ) : ℝ) ^ (N + 40) ≤ T.card / 32 := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : (2:ℝ) ^ (N + 40) = 2 ^ N * 2 ^ 40 := pow_add _ _ _
      have h2 : (S.card : ℝ) * 32 ≤ δ * S.card * 2 ^ (N + 40) := by
        rw [h1]
        have : (32:ℝ) ≤ δ * 2 ^ N * 2 ^ 40 := by nlinarith
        nlinarith
      have := mul_le_mul_of_nonneg_right hTc (by positivity : (0:ℝ) ≤ 2 ^ (N + 40))
      linarith
    obtain ⟨hBlk, hPure⟩ := pureBlk_two_of_anticomplete_compl G S A B (hA.trans hTS)
      (hB.trans hTS) hAB hanti (hw.trans hAc) (hw.trans hBc)
    refine ⟨2, le_rfl, ?_, _, hBlk, Or.inl hPure⟩
    push_cast
    linarith

/-! ### Section 5: 6.1, 6.2 -/

/-- Pairs of vertices of `S` that do not lie in one common part of `P` (paper, proof of 6.1: the
decided pairs of a layout; a pair with a vertex outside every part is decided). -/
noncomputable def decided (S : Finset V) (P : Finset (Finset V)) : Finset (V × V) :=
  (S ×ˢ S).filter fun p => ¬ ∃ X ∈ P, p.1 ∈ X ∧ p.2 ∈ X

/-- Adjacent pairs between two different parts of `P` that are not complete to each other
(paper, proof of 6.1: the wrong pairs of a layout, with `J` the graph of complete pairs). -/
noncomputable def wrong (G : SimpleGraph V) (P : Finset (Finset V)) : Finset (V × V) :=
  (P.offDiag.filter fun XY => ¬ Complete G XY.1 XY.2).biUnion
    fun XY => (XY.1 ×ˢ XY.2).filter fun p => G.Adj p.1 p.2

/-- A layout (proof of 6.1): disjoint parts of `S` of size `≥ ε^(2d)|S|`, with
`Σ |X|^(1/d) ≥ |S|^(1/d)` and at most `x` times as many wrong pairs as decided pairs. -/
structure IsLayout (G : SimpleGraph V) (S : Finset V) (ε x : ℝ) (d : ℕ)
    (P : Finset (Finset V)) : Prop where
  sub : ∀ X ∈ P, X ⊆ S
  disj : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y
  card : ∀ X ∈ P, ε ^ (2 * d) * S.card ≤ (X.card : ℝ)
  sum : (S.card : ℝ) ^ ((d : ℝ)⁻¹) ≤ ∑ X ∈ P, (X.card : ℝ) ^ ((d : ℝ)⁻¹)
  few_wrong : ((wrong G P).card : ℝ) ≤ x * (decided S P).card

/-- Membership in `wrong`: an adjacent pair between two different, not complete parts. -/
theorem mem_wrong {G : SimpleGraph V} {P : Finset (Finset V)} {p : V × V} :
    p ∈ wrong G P ↔ ∃ X ∈ P, ∃ Y ∈ P, X ≠ Y ∧ ¬ Complete G X Y ∧ p.1 ∈ X ∧ p.2 ∈ Y ∧
      G.Adj p.1 p.2 := by
  simp only [wrong, mem_biUnion, mem_filter, mem_offDiag, mem_product, Prod.exists]
  constructor
  · rintro ⟨X, Y, ⟨⟨hX, hY, hXY⟩, hc⟩, ⟨h1, h2⟩, h3⟩
    exact ⟨X, hX, Y, hY, hXY, hc, h1, h2, h3⟩
  · rintro ⟨X, hX, Y, hY, hXY, hc, h1, h2, h3⟩
    exact ⟨X, Y, ⟨⟨hX, hY, hXY⟩, hc⟩, ⟨h1, h2⟩, h3⟩

/-- The edges between two different parts that are not complete are wrong pairs. -/
theorem cross_le_card_wrong (G : SimpleGraph V) {P : Finset (Finset V)} {X Y : Finset V}
    (hX : X ∈ P) (hY : Y ∈ P) (hXY : X ≠ Y) (hc : ¬ Complete G X Y) :
    cross G X Y ≤ (wrong G P).card := by
  unfold cross
  apply card_le_card
  intro p hp
  rw [mem_filter, mem_product] at hp
  exact mem_wrong.mpr ⟨X, hX, Y, hY, hXY, hc, hp.1.1, hp.1.2, hp.2⟩

/-- Refining the parts keeps decided pairs decided. -/
theorem decided_mono (S : Finset V) {P P' : Finset (Finset V)}
    (h : ∀ Y ∈ P', ∃ X ∈ P, Y ⊆ X) : decided S P ⊆ decided S P' := by
  intro p hp
  simp only [decided, mem_filter] at hp ⊢
  refine ⟨hp.1, fun ⟨Y, hY, h1, h2⟩ => hp.2 ?_⟩
  obtain ⟨X, hX, hYX⟩ := h Y hY
  exact ⟨X, hX, hYX h1, hYX h2⟩

/-- In a pure or `x`-sparse blockade, two blocks that are not complete have at most
`x |B i| |B j|` edges between them. -/
theorem cross_le_of_pure_or_sparse (G : SimpleGraph V) {x : ℝ} (hx : 0 ≤ x) {B : ℕ → Finset V}
    {k : ℕ} (hBG : PureBlk G B k ∨ SparseBlk G x B k) {i j : ℕ} (hi : i < k) (hj : j < k)
    (hij : i ≠ j) (hc : ¬ Complete G (B i) (B j)) :
    (cross G (B i) (B j) : ℝ) ≤ x * (B i).card * (B j).card := by
  rcases hBG with hp | hs
  · rcases hp i hi j hj hij with h | h
    · exact absurd h hc
    · have : cross G (B i) (B j) = 0 := by
        unfold cross
        rw [card_eq_zero, filter_eq_empty_iff]
        intro p hp
        rw [mem_product] at hp
        exact h _ hp.1 _ hp.2
      rw [this]
      push_cast
      positivity
  · rcases lt_or_gt_of_ne hij with h | h
    · rw [cross_comm]
      calc (cross G (B j) (B i) : ℝ) ≤ x * (B j).card * (B i).card :=
            cross_le_of_sparseTo (hs i hi j hj h)
        _ = x * (B i).card * (B j).card := by ring
    · exact cross_le_of_sparseTo (hs j hj i hi h)

/-- A pure or `x`-sparse blockade is complete-or-weakly-`y`-sparse for every `y ≥ x`. -/
theorem coWBlk_of_pure_or_sparse (G : SimpleGraph V) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    {B : ℕ → Finset V} {k : ℕ} (hBG : PureBlk G B k ∨ SparseBlk G x B k) : CoWBlk G y B k := by
  intro i hi j hj hij
  by_cases hc : Complete G (B i) (B j)
  · exact Or.inl hc
  · right
    calc (cross G (B i) (B j) : ℝ) ≤ x * (B i).card * (B j).card :=
          cross_le_of_pure_or_sparse G hx hBG hi hj hij hc
      _ ≤ y * (B i).card * (B j).card := by gcongr

/-- (Claim 6.1.1) A layout with at least `1/ε` parts is the blockade 6.1 asks for: two parts
that are not complete carry at most `x |S|² ≤ ε^d |X||Y|` edges. -/
theorem claim611 (G : SimpleGraph V) (S : Finset V) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {d : ℕ}
    (hd : 1 ≤ d) {P : Finset (Finset V)} (hP : IsLayout G S ε (ε ^ (5 * d)) d P)
    (hk : 1 / ε ≤ P.card) :
    ∃ k : ℕ, 1 / ε ≤ k ∧ ∃ B, IsBlk B k ((ε ^ (5 * d)) ^ (2 * d) * S.card) S ∧
      CoWBlk G (ε ^ d) B k := by
  let e := P.equivFin
  let B : ℕ → Finset V := fun i => if h : i < P.card then (e.symm ⟨i, h⟩ : Finset V) else ∅
  have hBmem : ∀ i (h : i < P.card), B i ∈ P := fun i h => by
    simp only [B, dif_pos h]; exact (e.symm ⟨i, h⟩).2
  have hBne : ∀ i < P.card, ∀ j < P.card, i ≠ j → B i ≠ B j := by
    intro i hi j hj hij h
    simp only [B, dif_pos hi, dif_pos hj] at h
    exact hij (Fin.mk.inj_iff.mp (e.symm.injective (Subtype.ext h)))
  have hS0 : (0:ℝ) ≤ S.card := by positivity
  have hx1 : ε ^ (5 * d) ≤ ε := pow_le_of_le_one hε.le hε1.le (by omega)
  have hw : ∀ i < P.card, ε ^ (2 * d) * S.card ≤ (B i).card := fun i hi => hP.card _ (hBmem i hi)
  refine ⟨P.card, hk, B, ⟨fun i hi => hP.sub _ (hBmem i hi), fun i hi j hj hij =>
    hP.disj _ (hBmem i hi) _ (hBmem j hj) (hBne i hi j hj hij), fun i hi => le_trans ?_ (hw i hi)⟩,
    fun i hi j hj hij => ?_⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hx1 _) hS0
  · by_cases hc : Complete G (B i) (B j)
    · exact Or.inl hc
    · right
      have h1 := cross_le_card_wrong G (hBmem i hi) (hBmem j hj) (hBne i hi j hj hij) hc
      have h2 : ((decided S P).card : ℝ) ≤ S.card * S.card := by
        have : (decided S P).card ≤ (S ×ˢ S).card := card_le_card (filter_subset _ _)
        rw [card_product] at this
        exact_mod_cast this
      have h3 : ε ^ (2 * d) * S.card * (ε ^ (2 * d) * S.card) ≤ (B i).card * (B j).card :=
        mul_le_mul (hw i hi) (hw j hj) (by positivity) (Nat.cast_nonneg _)
      calc (cross G (B i) (B j) : ℝ) ≤ (wrong G P).card := by exact_mod_cast h1
        _ ≤ ε ^ (5 * d) * (decided S P).card := hP.few_wrong
        _ ≤ ε ^ (5 * d) * (S.card * S.card) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ε ^ d * (ε ^ (2 * d) * S.card * (ε ^ (2 * d) * S.card)) := by ring
        _ ≤ ε ^ d * ((B i).card * (B j).card) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = ε ^ d * (B i).card * (B j).card := by ring

/-- (Claim 6.1.2, the refinement step) Replacing a part `A` of a layout by the blocks of a pure
or `x`-sparse blockade in `A` (blocks of size `≥ ε^(2d)|S|` with `Σ |B i|^(1/d) ≥ |A|^(1/d)`)
gives a layout with `k - 1` more parts: new wrong pairs lie between blocks, at most `x` times the
newly decided pairs. -/
theorem layout_refine (G : SimpleGraph V) (S : Finset V) {ε x w : ℝ} {d : ℕ} (hx : 0 ≤ x)
    {P : Finset (Finset V)} (hP : IsLayout G S ε x d P) {A : Finset V} (hA : A ∈ P)
    {k : ℕ} {B : ℕ → Finset V} (hB : IsBlk B k w A) (hw0 : 0 < w)
    (hw : ε ^ (2 * d) * S.card ≤ w)
    (hsum : (A.card : ℝ) ^ ((d : ℝ)⁻¹) ≤ ∑ i ∈ range k, ((B i).card : ℝ) ^ ((d : ℝ)⁻¹))
    (hBG : PureBlk G B k ∨ SparseBlk G x B k) :
    ∃ P', IsLayout G S ε x d P' ∧ P'.card + 1 = P.card + k := by
  have hAS := hP.sub A hA
  have hBA : ∀ i < k, B i ⊆ A := hB.sub
  have hBne : ∀ i < k, (B i).Nonempty := fun i hi => by
    rw [← card_pos]
    have := hB.card i hi
    exact_mod_cast (show (0:ℝ) < (B i).card by linarith)
  have hinj : Set.InjOn B (range k : Set ℕ) := by
    intro i hi j hj h
    by_contra hij
    rw [coe_range, Set.mem_Iio] at hi hj
    have hd := hB.disj i hi j hj hij
    rw [h] at hd
    exact (hBne j hj).ne_empty (disjoint_self.mp hd)
  have hdisjQ : ∀ Y ∈ P.erase A, ∀ i < k, Disjoint Y (B i) := fun Y hY i hi =>
    disjoint_of_subset_right (hBA i hi) (hP.disj Y (mem_of_mem_erase hY) A hA (ne_of_mem_erase hY))
  set N := (range k).image B with hN
  have hmemN : ∀ {Y}, Y ∈ N ↔ ∃ i < k, B i = Y := by
    intro Y; simp only [hN, mem_image, mem_range]
  have hQN : Disjoint (P.erase A) N := by
    rw [Finset.disjoint_left]
    intro Y hY hYN
    obtain ⟨i, hi, rfl⟩ := hmemN.mp hYN
    exact (hBne i hi).ne_empty (disjoint_self.mp (hdisjQ _ hY i hi))
  have hNc : N.card = k := by rw [hN, card_image_of_injOn hinj, card_range]
  have hPc : 1 ≤ P.card := card_pos.mpr ⟨A, hA⟩
  set P' := P.erase A ∪ N with hP'
  have hP'c : P'.card + 1 = P.card + k := by
    rw [hP', card_union_of_disjoint hQN, card_erase_of_mem hA, hNc]
    omega
  have hcases : ∀ {Y}, Y ∈ P' → (Y ∈ P ∧ Y ≠ A ∧ ∀ i < k, Disjoint Y (B i)) ∨ ∃ i < k, B i = Y := by
    intro Y hY
    rcases mem_union.mp hY with hY | hY
    · exact Or.inl ⟨mem_of_mem_erase hY, ne_of_mem_erase hY, hdisjQ Y hY⟩
    · exact Or.inr (hmemN.mp hY)
  -- decided and wrong pairs
  set R := (range k).offDiag.biUnion fun ij => B ij.1 ×ˢ B ij.2 with hR
  set Rw := ((range k).offDiag.filter fun ij => ¬ Complete G (B ij.1) (B ij.2)).biUnion
    fun ij => (B ij.1 ×ˢ B ij.2).filter fun p => G.Adj p.1 p.2 with hRw
  have hdecP : decided S P ⊆ decided S P' := decided_mono S fun Y hY => by
    rcases hcases hY with ⟨hY, -, -⟩ | ⟨i, hi, rfl⟩
    · exact ⟨Y, hY, subset_rfl⟩
    · exact ⟨A, hA, hBA i hi⟩
  have hRdec : R ⊆ decided S P' := by
    intro p hp
    rw [hR, mem_biUnion] at hp
    obtain ⟨⟨i, j⟩, hij, hp⟩ := hp
    rw [mem_offDiag, mem_range, mem_range] at hij
    rw [mem_product] at hp
    simp only [decided, mem_filter, mem_product]
    refine ⟨⟨hAS (hBA i hij.1 hp.1), hAS (hBA j hij.2.1 hp.2)⟩, ?_⟩
    rintro ⟨Y, hY, h1, h2⟩
    rcases hcases hY with ⟨-, -, hYd⟩ | ⟨l, hl, rfl⟩
    · exact Finset.disjoint_left.mp (hYd i hij.1) h1 hp.1
    · have hli : l = i := by
        by_contra h; exact Finset.disjoint_left.mp (hB.disj l hl i hij.1 h) h1 hp.1
      have hlj : l = j := by
        by_contra h; exact Finset.disjoint_left.mp (hB.disj l hl j hij.2.1 h) h2 hp.2
      exact hij.2.2 (hli.symm.trans hlj)
  have hRdisj : Disjoint R (decided S P) := by
    rw [Finset.disjoint_left]
    intro p hp hpd
    rw [hR, mem_biUnion] at hp
    obtain ⟨⟨i, j⟩, hij, hp⟩ := hp
    rw [mem_offDiag, mem_range, mem_range] at hij
    rw [mem_product] at hp
    simp only [decided, mem_filter] at hpd
    exact hpd.2 ⟨A, hA, hBA i hij.1 hp.1, hBA j hij.2.1 hp.2⟩
  have hcardR : (R.card : ℝ) = ∑ ij ∈ (range k).offDiag, ((B ij.1).card : ℝ) * (B ij.2).card := by
    rw [hR, card_biUnion]
    · push_cast
      simp only [card_product, Nat.cast_mul]
    · intro a ha b hb hab
      rw [mem_coe, mem_offDiag, mem_range, mem_range] at ha hb
      show Disjoint (B a.1 ×ˢ B a.2) (B b.1 ×ˢ B b.2)
      rw [disjoint_product]
      by_cases h1 : a.1 = b.1
      · right; exact hB.disj _ ha.2.1 _ hb.2.1 (fun h2 => hab (Prod.ext h1 h2))
      · left; exact hB.disj _ ha.1 _ hb.1 h1
  have hRwR : (Rw.card : ℝ) ≤ x * R.card := by
    have h1 : Rw.card ≤ ∑ ij ∈ (range k).offDiag.filter (fun ij => ¬ Complete G (B ij.1) (B ij.2)),
        cross G (B ij.1) (B ij.2) := card_biUnion_le
    have h1' : (Rw.card : ℝ) ≤ ∑ ij ∈ (range k).offDiag.filter
        (fun ij => ¬ Complete G (B ij.1) (B ij.2)), (cross G (B ij.1) (B ij.2) : ℝ) := by
      exact_mod_cast h1
    rw [hcardR, mul_sum]
    refine h1'.trans ((sum_le_sum fun ij hij => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity))
    rw [mem_filter, mem_offDiag, mem_range, mem_range] at hij
    rw [← mul_assoc]
    exact cross_le_of_pure_or_sparse G hx hBG hij.1.1 hij.1.2.1 hij.1.2.2 hij.2
  have hW : wrong G P' ⊆ wrong G P ∪ Rw := by
    intro p hp
    obtain ⟨X, hX, Y, hY, hXY, hc, h1, h2, hadj⟩ := mem_wrong.mp hp
    rw [mem_union]
    rcases hcases hX with ⟨hX, hXA, -⟩ | ⟨i, hi, rfl⟩ <;>
      rcases hcases hY with ⟨hY, hYA, -⟩ | ⟨j, hj, rfl⟩
    · exact Or.inl (mem_wrong.mpr ⟨X, hX, Y, hY, hXY, hc, h1, h2, hadj⟩)
    · refine Or.inl (mem_wrong.mpr ⟨X, hX, A, hA, hXA, fun h => hc fun a ha b hb =>
        h a ha b (hBA j hj hb), h1, hBA j hj h2, hadj⟩)
    · refine Or.inl (mem_wrong.mpr ⟨A, hA, Y, hY, hYA.symm, fun h => hc fun a ha b hb =>
        h a (hBA i hi ha) b hb, hBA i hi h1, h2, hadj⟩)
    · right
      rw [hRw, mem_biUnion]
      refine ⟨(i, j), mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_range.mpr hi, mem_range.mpr hj,
        fun h => hXY (congrArg B h)⟩, hc⟩, mem_filter.mpr ⟨mem_product.mpr ⟨h1, h2⟩, hadj⟩⟩
  refine ⟨P', ⟨fun Y hY => ?_, fun X hX Y hY hXY => ?_, fun Y hY => ?_, ?_, ?_⟩, hP'c⟩
  · rcases hcases hY with ⟨hY, -, -⟩ | ⟨i, hi, rfl⟩
    · exact hP.sub Y hY
    · exact (hBA i hi).trans hAS
  · rcases hcases hX with ⟨hX, hXA, hXd⟩ | ⟨i, hi, rfl⟩ <;>
      rcases hcases hY with ⟨hY, hYA, hYd⟩ | ⟨j, hj, rfl⟩
    · exact hP.disj X hX Y hY hXY
    · exact hXd j hj
    · exact (hYd i hi).symm
    · exact hB.disj i hi j hj (fun h => hXY (congrArg B h))
  · rcases hcases hY with ⟨hY, -, -⟩ | ⟨i, hi, rfl⟩
    · exact hP.card Y hY
    · exact hw.trans (hB.card i hi)
  · rw [hP', sum_union hQN, hN, sum_image hinj]
    have := hP.sum
    rw [← sum_erase_add P _ hA] at this
    linarith
  · have hc1 : ((decided S P).card : ℝ) + R.card ≤ (decided S P').card := by
      have : (decided S P ∪ R).card ≤ (decided S P').card := card_le_card (union_subset hdecP hRdec)
      rw [card_union_of_disjoint hRdisj.symm] at this
      exact_mod_cast this
    have hc2 : ((wrong G P').card : ℝ) ≤ (wrong G P).card + Rw.card := by
      have := (card_le_card hW).trans (card_union_le _ _)
      exact_mod_cast this
    have := hP.few_wrong
    calc ((wrong G P').card : ℝ) ≤ (wrong G P).card + Rw.card := hc2
      _ ≤ x * (decided S P).card + x * R.card := add_le_add this hRwR
      _ = x * ((decided S P).card + R.card) := by ring
      _ ≤ x * (decided S P').card := mul_le_mul_of_nonneg_left hc1 hx

/-- (6.1) Layout argument: if every subset `F` with `|F| ≥ ε^d |S|` has a pure or
`ε^(5d)`-sparse `(k, |F|/k^d)`-blockade (`2 ≤ k ≤ ε^(-5d)`), then `S` has a blockade of length
`≥ 1/ε` and width `ε^(10d²)|S|` whose pairs are complete or weakly `ε^d`-sparse. Proof: refine a
layout (`IsLayout`) at its largest part until it has `1/ε` parts (`claim611`, `layout_refine`). -/
theorem thm61 (G : SimpleGraph V) (S : Finset V) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (d : ℕ) (hd : 1 ≤ d) (hcard : (1 / ε) ^ (10 * d ^ 2) ≤ (S.card : ℝ))
    (hyp : ∀ F ⊆ S, ε ^ d * S.card ≤ F.card →
      ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ 1 / ε ^ (5 * d) ∧ ∃ B, IsBlk B k (F.card / (k : ℝ) ^ d) F ∧
        (PureBlk G B k ∨ SparseBlk G (ε ^ (5 * d)) B k)) :
    ∃ k : ℕ, 1 / ε ≤ k ∧ ∃ B, IsBlk B k ((ε ^ (5 * d)) ^ (2 * d) * S.card) S ∧
      CoWBlk G (ε ^ d) B k := by
  by_contra hcon
  have hε1 : ε < 1 := by linarith
  set x := ε ^ (5 * d) with hxdef
  have hx0 : 0 < x := by positivity
  have hxε : x ≤ ε := pow_le_of_le_one hε.le hε1.le (by omega)
  have hS1 : (1:ℝ) ≤ S.card :=
    le_trans (one_le_pow₀ (by rw [le_div_iff₀ hε]; linarith)) hcard
  have hd0 : d ≠ 0 := by omega
  have hdinv : (0:ℝ) ≤ (d:ℝ)⁻¹ := by positivity
  have step : ∀ P, IsLayout G S ε x d P → ∃ P', IsLayout G S ε x d P' ∧ P.card < P'.card := by
    intro P hP
    have hPc : (P.card : ℝ) < 1 / ε := by
      by_contra h
      push_neg at h
      exact hcon (claim611 G S hε hε1 hd hP h)
    have hPne : P.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      have h1 := hP.sum
      rw [sum_empty] at h1
      have : (0:ℝ) < (S.card : ℝ) ^ ((d:ℝ)⁻¹) := Real.rpow_pos_of_pos (by linarith) _
      linarith
    obtain ⟨A, hA, hmax⟩ := exists_max_image P (fun X => X.card) hPne
    have hAS := hP.sub A hA
    have hsumle : ∑ X ∈ P, (X.card : ℝ) ^ ((d:ℝ)⁻¹) ≤ P.card * (A.card : ℝ) ^ ((d:ℝ)⁻¹) := by
      have := sum_le_card_nsmul P (fun X => (X.card : ℝ) ^ ((d:ℝ)⁻¹)) ((A.card:ℝ) ^ ((d:ℝ)⁻¹))
        (fun X hX => Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmax X hX) hdinv)
      simpa [nsmul_eq_mul] using this
    have hroot : ε * (S.card : ℝ) ^ ((d:ℝ)⁻¹) ≤ (A.card : ℝ) ^ ((d:ℝ)⁻¹) := by
      have h1 := hP.sum.trans hsumle
      have h2 : (P.card:ℝ) * (A.card : ℝ) ^ ((d:ℝ)⁻¹) ≤ (1 / ε) * (A.card : ℝ) ^ ((d:ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_right hPc.le (by positivity)
      have h3 := h1.trans h2
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hε] at h3
      linarith
    have hAbig : ε ^ d * S.card ≤ A.card := by
      have := pow_le_pow_left₀ (by positivity) hroot d
      rwa [mul_pow, Real.rpow_inv_natCast_pow (by positivity) hd0,
        Real.rpow_inv_natCast_pow (by positivity) hd0] at this
    obtain ⟨k, hk2, hkx, B, hB, hBG⟩ := hyp A hAS hAbig
    have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hA0 : (0:ℝ) < A.card := lt_of_lt_of_le (by positivity) hAbig
    have hw0 : 0 < (A.card : ℝ) / (k:ℝ) ^ d := by positivity
    by_cases hkε : 1 / ε ≤ k
    · refine absurd ⟨k, hkε, B, hB.mono hAS ?_, coWBlk_of_pure_or_sparse G hx0.le
        (pow_le_pow_of_le_one hε.le hε1.le (by omega)) hBG⟩ hcon
      rw [le_div_iff₀ (by positivity)]
      have hxk : x * k ≤ 1 := by rw [le_div_iff₀ hx0] at hkx; linarith
      have hxe : x ^ d ≤ ε ^ d := pow_le_pow_left₀ hx0.le hxε d
      calc x ^ (2 * d) * S.card * (k:ℝ) ^ d = x ^ d * S.card * (x * k) ^ d := by ring
        _ ≤ x ^ d * S.card * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hxk) (by positivity)
        _ ≤ ε ^ d * S.card := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hxe (by positivity)
        _ ≤ A.card := hAbig
    · push_neg at hkε
      have hwk : ε ^ (2 * d) * S.card ≤ (A.card : ℝ) / (k:ℝ) ^ d := by
        rw [le_div_iff₀ (by positivity)]
        have hek : ε * k ≤ 1 := by rw [lt_div_iff₀ hε] at hkε; linarith
        calc ε ^ (2 * d) * S.card * (k:ℝ) ^ d = ε ^ d * S.card * (ε * k) ^ d := by ring
          _ ≤ ε ^ d * S.card * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hek) (by positivity)
          _ ≤ A.card := by rw [mul_one]; exact hAbig
      have hsumB : (A.card : ℝ) ^ ((d:ℝ)⁻¹) ≤ ∑ i ∈ range k, ((B i).card : ℝ) ^ ((d:ℝ)⁻¹) := by
        have hterm : ∀ i ∈ range k,
            (A.card : ℝ) ^ ((d:ℝ)⁻¹) / k ≤ ((B i).card : ℝ) ^ ((d:ℝ)⁻¹) := by
          intro i hi
          have := Real.rpow_le_rpow hw0.le (hB.card i (mem_range.mp hi)) hdinv
          rwa [Real.div_rpow (by positivity) (by positivity),
            Real.pow_rpow_inv_natCast hk0.le hd0] at this
        have := card_nsmul_le_sum (range k) _ _ hterm
        rw [card_range, nsmul_eq_mul, mul_div_cancel₀ _ hk0.ne'] at this
        exact this
      obtain ⟨P', hP', hc⟩ := layout_refine G S hx0.le hP hA hB hw0 hwk hsumB hBG
      exact ⟨P', hP', by omega⟩
  have hinit : IsLayout G S ε x d {S} := by
    refine ⟨fun X hX => (mem_singleton.mp hX).subset, fun X hX Y hY h =>
      absurd ((mem_singleton.mp hX).trans (mem_singleton.mp hY).symm) h, fun X hX => ?_,
      by rw [sum_singleton], ?_⟩
    · rw [mem_singleton.mp hX]
      have : ε ^ (2 * d) ≤ 1 := pow_le_one₀ hε.le hε1.le
      nlinarith
    · have : wrong G {S} = ∅ := by
        ext p
        simp only [mem_wrong, mem_singleton, notMem_empty, iff_false]
        rintro ⟨X, rfl, Y, rfl, h, -⟩
        exact h rfl
      rw [this, card_empty]
      push_cast
      positivity
  have hall : ∀ n : ℕ, ∃ P, IsLayout G S ε x d P ∧ n ≤ P.card := by
    intro n
    induction n with
    | zero => exact ⟨{S}, hinit, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨P, hP, hn⟩ := ih
      obtain ⟨P', hP', hlt⟩ := step P hP
      exact ⟨P', hP', by omega⟩
  obtain ⟨P, hP, hn⟩ := hall ⌈1 / ε⌉₊
  exact hcon (claim611 G S hε hε1 hd hP ((Nat.le_ceil _).trans (by exact_mod_cast hn)))

/-- (6.2 = 3.4) In a large house-free set, a blockade of length `≥ 1/ε` and width
`ε^(10d²)|S|` whose pairs are complete or weakly `ε^d`-sparse: 5.5 with `x = ε^(5d)`, then 6.1. -/
theorem lemma62 : ∃ d : ℕ, 40 ≤ d ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V),
      FreeOn house G S → (1 / ε) ^ (10 * d ^ 2) ≤ (S.card : ℝ) →
      ∃ k : ℕ, 1 / ε ≤ k ∧ ∃ B, IsBlk B k (ε ^ (10 * d ^ 2) * S.card) S ∧
        CoWBlk G (ε ^ d) B k := by
  obtain ⟨d, hd40, h55⟩ := lemma55
  refine ⟨d, hd40, ?_⟩
  intro ε hε hε2 V _ _ G S hS hcard
  have hε1 : ε < 1 := by linarith
  have hd : 1 ≤ d := by omega
  have hx : 0 < ε ^ (5 * d) := by positivity
  have hxd : ε ^ (5 * d) < 2⁻¹ ^ d := by
    calc ε ^ (5 * d) ≤ ε ^ d := pow_le_pow_of_le_one hε.le hε1.le (by omega)
      _ < 2⁻¹ ^ d := pow_lt_pow_left₀ (by linarith) hε.le (by omega)
  have hyp : ∀ F ⊆ S, ε ^ d * S.card ≤ F.card →
      ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ 1 / ε ^ (5 * d) ∧ ∃ B, IsBlk B k (F.card / (k : ℝ) ^ d) F ∧
        (PureBlk G B k ∨ SparseBlk G (ε ^ (5 * d)) B k) := by
    intro F hF hFc
    apply h55 hx hxd G F (hS.mono hF)
    set u := 1 / ε with hu
    have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hε]; linarith
    have hεu : ε * u = 1 := by rw [hu]; field_simp
    have e1 : (1 / ε ^ (5 * d)) ^ d = u ^ (5 * d * d) := by
      rw [hu, one_div_pow, one_div_pow, ← pow_mul]
    rw [e1]
    have h1 : u ^ (5 * d * d) * u ^ d ≤ u ^ (10 * d ^ 2) := by
      rw [← pow_add]; exact pow_le_pow_right₀ hu1 (by nlinarith)
    have h2 : ε ^ d * u ^ d = 1 := by rw [← mul_pow, hεu, one_pow]
    calc u ^ (5 * d * d) = ε ^ d * (u ^ (5 * d * d) * u ^ d) := by
          rw [show ε ^ d * (u ^ (5 * d * d) * u ^ d) = u ^ (5 * d * d) * (ε ^ d * u ^ d) by ring,
            h2, mul_one]
      _ ≤ ε ^ d * u ^ (10 * d ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ε ^ d * S.card := mul_le_mul_of_nonneg_left hcard (by positivity)
      _ ≤ F.card := hFc
  obtain ⟨k, hk, B, hB, hBc⟩ := thm61 G S hε hε2 d hd hcard hyp
  refine ⟨k, hk, B, ?_, hBc⟩
  rwa [← pow_mul, show 5 * d * (2 * d) = 10 * d ^ 2 by ring] at hB

/-! ### Section 6: 7.1, 7.2 -/

/-- Edges between `A` and `B` can only grow with `A` and `B`. -/
theorem cross_mono (G : SimpleGraph V) {A A' B B' : Finset V} (hA : A ⊆ A') (hB : B ⊆ B') :
    cross G A B ≤ cross G A' B' := by
  unfold cross
  exact card_le_card (filter_subset_filter _ (product_subset_product hA hB))

/-- Edges from `X` into disjoint parts `W t ⊆ A` add up to at most the edges from `X` into `A`. -/
theorem sum_cross_parts_le (G : SimpleGraph V) (X A : Finset V) {a : ℕ} (W : Fin a → Finset V)
    (hWd : ∀ i j, i ≠ j → Disjoint (W i) (W j)) (hWs : ∀ j, W j ⊆ A) :
    ∑ t, cross G X (W t) ≤ cross G X A := by
  simp only [cross_eq_sum]
  rw [Finset.sum_comm]
  apply sum_le_sum
  intro x _
  rw [← card_biUnion]
  · apply card_le_card
    intro z hz
    simp only [mem_biUnion, mem_filter] at hz ⊢
    obtain ⟨t, -, hz, h⟩ := hz
    exact ⟨hWs t hz, h⟩
  · intro i _ j _ hij
    exact disjoint_filter_filter (hWd i j hij)

/-- Averaging over equal chunks: a set `A` with `|A| ≥ m ≥ 1` has a subset `Z` of size exactly
`m` that keeps, up to a factor `2n`, the edge bounds of `A` towards at most `n` given sets:
`e(X p, Z) ≤ 2n c m²` when `e(X p, A) ≤ c m |A|`, and `e(Z, Y r) ≤ 2n δ m |Y r|` when
`e(A, Y r) ≤ δ |A| |Y r|`. To replace a random `m`-subset (paper 7.1.1) by a deterministic one:
cut `A` into `⌊|A|/m⌋` chunks of size `m` and take the best. -/
theorem exists_chunk_sparse (G : SimpleGraph V) (A : Finset V) {m : ℕ} (hm : 1 ≤ m)
    (hmA : m ≤ A.card) {ι : Type} (P L : Finset ι) (X Y : ι → Finset V) {n : ℕ}
    (hn : P.card + L.card ≤ n) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hY : ∀ r ∈ L, (Y r).Nonempty)
    (hP : ∀ p ∈ P, (cross G (X p) A : ℝ) ≤ c * m * A.card)
    (hL : ∀ r ∈ L, (cross G A (Y r) : ℝ) ≤ δ * A.card * (Y r).card) :
    ∃ Z ⊆ A, Z.card = m ∧ (∀ p ∈ P, (cross G (X p) Z : ℝ) ≤ 2 * n * c * m ^ 2) ∧
      ∀ r ∈ L, (cross G Z (Y r) : ℝ) ≤ 2 * n * δ * m * (Y r).card := by
  set a := A.card / m with ha
  have ha1 : 1 ≤ a := (Nat.one_le_div_iff (by omega)).mpr hmA
  obtain ⟨W, hWd, hWs, hWc⟩ := exists_disjoint_parts A m a (Nat.div_mul_le_self _ _)
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have ha0 : (1:ℝ) ≤ a := by exact_mod_cast ha1
  have hA2 : (A.card : ℝ) ≤ 2 * a * m := by
    have h1 : A.card < m * (A.card / m + 1) := Nat.lt_mul_div_succ _ (by omega)
    have h2 : (A.card : ℝ) + 1 ≤ m * (a + 1) := by rw [← ha] at h1; exact_mod_cast h1
    nlinarith
  by_cases hn0 : n = 0
  · have hP0 : P = ∅ := by rw [← card_eq_zero]; omega
    have hL0 : L = ∅ := by rw [← card_eq_zero]; omega
    exact ⟨W ⟨0, by omega⟩, hWs _, hWc _, by simp [hP0], by simp [hL0]⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hYc : ∀ r ∈ L, (0:ℝ) < (Y r).card := fun r hr => by exact_mod_cast (hY r hr).card_pos
  set F : Fin a → ℝ := fun t => ∑ p ∈ P, (cross G (X p) (W t) : ℝ) / (2 * n * c * m ^ 2) +
    ∑ r ∈ L, (cross G (W t) (Y r) : ℝ) / (2 * n * δ * m * (Y r).card) with hF
  have hterm : (A.card : ℝ) / (2 * n * m) ≤ a / n := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsum : ∑ t, F t ≤ ∑ t : Fin a, (1:ℝ) := by
    simp only [hF, sum_add_distrib]
    rw [Finset.sum_comm (s := (univ : Finset (Fin a))) (t := P),
      Finset.sum_comm (s := (univ : Finset (Fin a))) (t := L)]
    have e1 : ∀ p ∈ P, ∑ t, (cross G (X p) (W t) : ℝ) / (2 * n * c * m ^ 2) ≤ (a : ℝ) / n := by
      intro p hp
      rw [← sum_div, div_le_iff₀ (by positivity)]
      have h1 : (∑ t, (cross G (X p) (W t) : ℝ)) ≤ cross G (X p) A := by
        exact_mod_cast sum_cross_parts_le G (X p) A W hWd hWs
      have h2 := hP p hp
      have h3 : c * m * A.card ≤ a / n * (2 * n * c * m ^ 2) := by
        have : a / n * (2 * n * c * m ^ 2) = (c * m) * (2 * a * m) := by field_simp
        rw [this]; exact mul_le_mul_of_nonneg_left hA2 (by positivity)
      linarith
    have e2 : ∀ r ∈ L, ∑ t, (cross G (W t) (Y r) : ℝ) / (2 * n * δ * m * (Y r).card) ≤
        (a : ℝ) / n := by
      intro r hr
      have hy := hYc r hr
      rw [← sum_div, div_le_iff₀ (by positivity)]
      have h1 : (∑ t, (cross G (W t) (Y r) : ℝ)) ≤ cross G A (Y r) := by
        have h0 : ∑ t, cross G (W t) (Y r) ≤ cross G A (Y r) :=
          calc ∑ t, cross G (W t) (Y r) = ∑ t, cross G (Y r) (W t) :=
                sum_congr rfl fun t _ => cross_comm _ _ _
            _ ≤ cross G (Y r) A := sum_cross_parts_le G (Y r) A W hWd hWs
            _ = cross G A (Y r) := cross_comm _ _ _
        exact_mod_cast h0
      have h2 := hL r hr
      have h3 : δ * A.card * (Y r).card ≤ a / n * (2 * n * δ * m * (Y r).card) := by
        have : a / n * (2 * n * δ * m * (Y r).card) = (δ * (Y r).card) * (2 * a * m) := by
          field_simp
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_left hA2 (mul_pos hδ hy).le]
      linarith
    have s1 := sum_le_sum e1
    have s2 := sum_le_sum e2
    rw [sum_const, nsmul_eq_mul] at s1 s2
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hPL : ((P.card : ℝ) + L.card) ≤ n := by exact_mod_cast hn
    have : (P.card : ℝ) * (a / n) + L.card * (a / n) ≤ a := by
      rw [← add_mul, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  obtain ⟨t, -, ht⟩ := exists_le_of_sum_le (s := univ) ⟨⟨0, by omega⟩, mem_univ _⟩ hsum
  have hnn1 : 0 ≤ ∑ p ∈ P, (cross G (X p) (W t) : ℝ) / (2 * n * c * m ^ 2) :=
    sum_nonneg fun _ _ => by positivity
  have hnn2 : 0 ≤ ∑ r ∈ L, (cross G (W t) (Y r) : ℝ) / (2 * n * δ * m * (Y r).card) :=
    sum_nonneg fun _ _ => by positivity
  refine ⟨W t, hWs t, hWc t, fun p hp => ?_, fun r hr => ?_⟩
  · have h1 := single_le_sum (f := fun p => (cross G (X p) (W t) : ℝ) / (2 * n * c * m ^ 2))
      (fun _ _ => by positivity) hp
    have h2 : (cross G (X p) (W t) : ℝ) / (2 * n * c * m ^ 2) ≤ 1 := by
      simp only [hF] at ht; linarith
    rwa [div_le_one (by positivity)] at h2
  · have hy := hYc r hr
    have h1 := single_le_sum (f := fun r => (cross G (W t) (Y r) : ℝ) /
      (2 * n * δ * m * (Y r).card)) (fun _ _ => by positivity) hr
    have h2 : (cross G (W t) (Y r) : ℝ) / (2 * n * δ * m * (Y r).card) ≤ 1 := by
      simp only [hF] at ht; linarith
    rwa [div_le_one (by positivity)] at h2

/-- (Claim 7.1.1, first step) From blocks `A i` (`i < ℓ`) of size `≥ m` whose pairs with `Q i j`
carry at most `δ |A i| |A j|` edges, subsets `X i ⊆ A i` of size exactly `m` whose pairs with
`Q i j` (`i < j`) carry at most `4ℓ²δ m²` edges. The paper takes random `m`-subsets; here the
chunks are chosen one block at a time (`exists_chunk_sparse`), keeping each chosen `X i` sparse
to the later whole blocks. -/
theorem exists_equal_sparse_subsets (G : SimpleGraph V) (A : ℕ → Finset V) {ℓ m : ℕ}
    (hm : 1 ≤ m) (hmA : ∀ i < ℓ, m ≤ (A i).card) (Q : ℕ → ℕ → Prop) {δ : ℝ} (hδ : 0 < δ)
    (hQ : ∀ i < ℓ, ∀ j < ℓ, i ≠ j → Q i j →
      (cross G (A i) (A j) : ℝ) ≤ δ * (A i).card * (A j).card) :
    ∃ X : ℕ → Finset V, (∀ i < ℓ, X i ⊆ A i ∧ (X i).card = m) ∧
      ∀ i < ℓ, ∀ j < ℓ, i < j → Q i j → (cross G (X i) (X j) : ℝ) ≤ 4 * ℓ ^ 2 * δ * m ^ 2 := by
  set c : ℝ := 2 * ℓ * δ with hcdef
  have key : ∀ s ≤ ℓ, ∃ X : ℕ → Finset V, (∀ i < s, X i ⊆ A i ∧ (X i).card = m) ∧
      (∀ i < s, ∀ j < s, i < j → Q i j → (cross G (X i) (X j) : ℝ) ≤ 2 * ℓ * c * m ^ 2) ∧
      (∀ i < s, ∀ r < ℓ, s ≤ r → Q i r → (cross G (X i) (A r) : ℝ) ≤ c * m * (A r).card) := by
    intro s
    induction s with
    | zero => intro _; exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
    | succ s ih =>
      intro hs
      obtain ⟨X, h1, h2, h3⟩ := ih (by omega)
      have hℓ : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
      have hc : 0 < c := by positivity
      obtain ⟨Z, hZA, hZc, hZP, hZL⟩ := exists_chunk_sparse G (A s) hm (hmA s (by omega))
        ((range s).filter (fun p => Q p s)) ((Ioo s ℓ).filter (fun r => Q s r)) X A
        (n := ℓ) (by
          have e1 := card_filter_le (range s) (fun p => Q p s)
          have e2 := card_filter_le (Ioo s ℓ) (fun r => Q s r)
          rw [card_range] at e1
          rw [Nat.card_Ioo] at e2
          omega) hc hδ
        (fun r hr => by
          rw [mem_filter, mem_Ioo] at hr
          exact card_pos.mp (by have := hmA r hr.1.2; omega))
        (fun p hp => by
          rw [mem_filter, mem_range] at hp
          exact h3 p hp.1 s (by omega) le_rfl hp.2)
        (fun r hr => by
          rw [mem_filter, mem_Ioo] at hr
          exact hQ s (by omega) r hr.1.2 (by omega) hr.2)
      refine ⟨fun i => if i = s then Z else X i, fun i hi => ?_, fun i hi j hj hij hq => ?_,
        fun i hi r hr hsr hq => ?_⟩
      · beta_reduce
        by_cases h : i = s
        · rw [if_pos h]; subst h; exact ⟨hZA, hZc⟩
        · rw [if_neg h]; exact h1 i (by omega)
      · beta_reduce
        by_cases h : j = s
        · subst h
          rw [if_neg (show i ≠ j by omega), if_pos rfl]
          exact hZP i (mem_filter.mpr ⟨mem_range.mpr hij, hq⟩)
        · rw [if_neg h, if_neg (show i ≠ s by omega)]
          exact h2 i (by omega) j (by omega) hij hq
      · beta_reduce
        by_cases h : i = s
        · subst h
          rw [if_pos rfl]
          have := hZL r (mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, hr⟩, hq⟩)
          rw [hcdef]; linarith
        · rw [if_neg h]
          exact h3 i (by omega) r hr (by omega) hq
  obtain ⟨X, h1, h2, -⟩ := key ℓ le_rfl
  refine ⟨X, h1, fun i hi j hj hij hq => (h2 i hi j hj hij hq).trans (le_of_eq ?_)⟩
  rw [hcdef]; ring

/-- (Claim 7.1.1) From a blockade `A 0, …, A (ℓ-1)` with blocks of size `≥ m` whose pairs are
complete or carry at most `δ |A i| |A j|` edges, and `τ ≥ 8ℓ³δ`: either a complete
`(k, m/(2k²))`-blockade (4.1), or anticonnected blocks `B i ⊆ A i` with `m ≤ 2k|B i|`,
`|B i| ≤ m`, whose pairs are complete or have every vertex of `B i` with fewer than `τ m`
neighbours in `B j`. Paper's version with the corrections: equal-size `X i ⊆ A i`
(`exists_equal_sparse_subsets`), drop the vertices of `X i` with many neighbours in some
`X j`, then 4.1 in what is left; sparseness is measured against the common size `m`. -/
theorem claim711 (G : SimpleGraph V) (S : Finset V) (A : ℕ → Finset V) {ℓ m k : ℕ}
    (hm : 1 ≤ m) (hk : 2 ≤ k) (hAS : ∀ i < ℓ, A i ⊆ S) (hmA : ∀ i < ℓ, m ≤ (A i).card)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ : 8 * (ℓ : ℝ) ^ 3 * δ ≤ τ)
    (hA : ∀ i < ℓ, ∀ j < ℓ, i ≠ j → Complete G (A i) (A j) ∨
      (cross G (A i) (A j) : ℝ) ≤ δ * (A i).card * (A j).card) :
    (∃ B, IsBlk B k (m / (2 * (k : ℝ) ^ 2)) S ∧ CompleteBlk G B k) ∨
    ∃ B : ℕ → Finset V, (∀ i < ℓ, B i ⊆ A i ∧ (B i).card ≤ m ∧ (m : ℝ) ≤ 2 * k * (B i).card ∧
        (B i).Nonempty ∧ (Gᶜ.induce (B i : Set V)).Connected) ∧
      ∀ i < ℓ, ∀ j < ℓ, i ≠ j → Complete G (B i) (B j) ∨
        ∀ v ∈ B i, (((B j).filter (G.Adj v)).card : ℝ) < τ * m := by
  have hcs : ∀ {P Q : Finset V}, Complete G P Q → Complete G Q P :=
    fun h a ha b hb => (h b hb a ha).symm
  obtain ⟨X, hX, hXc⟩ := exists_equal_sparse_subsets G A hm hmA
    (fun i j => ¬ Complete G (A i) (A j)) hδ (fun i hi j hj hij hq => by
      rcases hA i hi j hj hij with h | h
      · exact absurd h hq
      · exact h)
  set θ : ℝ := 4 * ℓ ^ 2 * δ with hθ
  have hX2 : ∀ i < ℓ, ∀ j < ℓ, i ≠ j → ¬ Complete G (A i) (A j) →
      (cross G (X i) (X j) : ℝ) ≤ θ * m ^ 2 := by
    intro i hi j hj hij hq
    rcases lt_or_gt_of_ne hij with h | h
    · exact hXc i hi j hj h hq
    · rw [cross_comm]; exact hXc j hj i hi h (fun hc => hq (hcs hc))
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  -- the vertices of `X i` with few neighbours in every non-complete `X j`
  set D : ℕ → Finset V := fun i => (X i).filter fun v => ∀ j < ℓ, j ≠ i →
    ¬ Complete G (A i) (A j) → (((X j).filter (G.Adj v)).card : ℝ) < τ * m with hD
  have hDX : ∀ i, D i ⊆ X i := fun i => filter_subset _ _
  have hDc : ∀ i < ℓ, (m : ℝ) ≤ 2 * (D i).card := by
    intro i hi
    have hℓ : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
    have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) hτ
    set J := (range ℓ).filter fun j => j ≠ i ∧ ¬ Complete G (A i) (A j)
    set C : ℕ → Finset V := fun j => (X i).filter fun v =>
      τ * m ≤ (((X j).filter (G.Adj v)).card : ℝ)
    have hsub : X i \ D i ⊆ J.biUnion C := by
      intro v hv
      rw [Finset.mem_sdiff] at hv
      simp only [hD, mem_filter, not_and, not_forall, not_lt] at hv
      obtain ⟨j, hj, hji, hq, hc⟩ := hv.2 hv.1
      exact mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr hj, hji, hq⟩,
        mem_filter.mpr ⟨hv.1, hc⟩⟩
    have hC : ∀ j ∈ J, ((C j).card : ℝ) ≤ θ * m / τ := by
      intro j hj
      rw [mem_filter, mem_range] at hj
      rw [le_div_iff₀ hτ0]
      have h1 : τ * m * (C j).card ≤ cross G (C j) (X j) := by
        rw [cross_eq_sum]
        push_cast
        have := sum_le_sum (s := C j) (f := fun _ => τ * m)
          (g := fun v => (((X j).filter (G.Adj v)).card : ℝ)) (fun v hv => (mem_filter.mp hv).2)
        simp only [sum_const, nsmul_eq_mul] at this
        linarith
      have h2 : (cross G (C j) (X j) : ℝ) ≤ cross G (X i) (X j) := by
        exact_mod_cast cross_mono G (filter_subset _ _) subset_rfl
      have h3 := hX2 i hi j hj.1 (Ne.symm hj.2.1) hj.2.2
      nlinarith
    have hJ : (J.card : ℝ) ≤ ℓ := by
      have := card_filter_le (range ℓ) fun j => j ≠ i ∧ ¬ Complete G (A i) (A j)
      rw [card_range] at this
      exact_mod_cast this
    have h1 : ((X i \ D i).card : ℝ) ≤ J.card * (θ * m / τ) := by
      have := (card_le_card hsub).trans card_biUnion_le
      have h' : ((X i \ D i).card : ℝ) ≤ ∑ j ∈ J, ((C j).card : ℝ) := by exact_mod_cast this
      have := sum_le_sum hC
      rw [sum_const, nsmul_eq_mul] at this
      linarith
    have h2 : (J.card : ℝ) * (θ * m / τ) ≤ m / 2 := by
      have : (J.card : ℝ) * (θ * m / τ) ≤ ℓ * (θ * m / τ) :=
        mul_le_mul_of_nonneg_right hJ (by positivity)
      refine this.trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ hτ0 (by norm_num)]
      have : ℓ * θ * 2 ≤ τ := by rw [hθ]; nlinarith
      nlinarith
    have h3 : ((X i \ D i).card : ℝ) = m - (D i).card := by
      rw [card_sdiff_of_subset (hDX i), (hX i hi).2]
      have : (D i).card ≤ m := (hX i hi).2 ▸ card_le_card (hDX i)
      push_cast [this]; ring
    linarith
  by_cases hL : ∃ B, IsBlk B k (m / (2 * (k : ℝ) ^ 2)) S ∧ CompleteBlk G B k
  · exact Or.inl hL
  right
  have hT : ∀ i, i < ℓ → ∃ T, T ⊆ D i ∧ T.Nonempty ∧ ((D i).card : ℝ) ≤ k * T.card ∧
      (Gᶜ.induce (T : Set V)).Connected := by
    intro i hi
    rcases lemma41 G (D i) k hk with ⟨T, hT, hne, hc, hcon⟩ | ⟨B, hB, hBc⟩
    · exact ⟨T, hT, hne, hc, hcon⟩
    · refine absurd ⟨B, hB.mono ((hDX i).trans ((hX i hi).1.trans (hAS i hi))) ?_, hBc⟩ hL
      have hk0 : (0:ℝ) < (k:ℝ) ^ 2 := by positivity
      rw [div_le_div_iff₀ (by positivity) hk0]
      have := hDc i hi
      nlinarith
  choose! B hB using hT
  refine ⟨B, fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hB i hi
    refine ⟨h1.trans ((hDX i).trans (hX i hi).1), ?_, ?_, h2, h4⟩
    · exact (hX i hi).2 ▸ card_le_card (h1.trans (hDX i))
    · have := hDc i hi
      nlinarith
  · by_cases hc : Complete G (A i) (A j)
    · left
      intro a ha b hb
      exact hc a ((hB i hi).1.trans ((hDX i).trans (hX i hi).1) ha) b
        ((hB j hj).1.trans ((hDX j).trans (hX j hj).1) hb)
    · right
      intro v hv
      have hvD := (hB i hi).1 hv
      simp only [hD, mem_filter] at hvD
      have := hvD.2 j hj (Ne.symm hij) hc
      have hle : (((B j).filter (G.Adj v)).card : ℝ) ≤ ((X j).filter (G.Adj v)).card := by
        exact_mod_cast card_le_card (filter_subset_filter _ ((hB j hj).1.trans (hDX j)))
      linarith

/-- A vertex mixed on a set: it has a neighbour and a non-neighbour there. -/
def Mixed (G : SimpleGraph V) (v : V) (X : Finset V) : Prop :=
  (∃ a ∈ X, G.Adj v a) ∧ ∃ z ∈ X, ¬ G.Adj v z

/-- (Claim 7.1.2) In a house-free `S`, take disjoint anticonnected blocks `B i` of size `≥ b`
whose pairs are complete or have every vertex with `≤ η b` neighbours in the other block. A
vertex `v` outside the blocks is mixed on blocks `R` no two of which are complete (a house
otherwise), so `b`-subsets of the blocks of `R` form a set of size `|R| b` in which every vertex
has at most `b + |R| η b` neighbours. -/
theorem claim712 (G : SimpleGraph V) (S : Finset V) (hS : FreeOn house G S) (B : ℕ → Finset V)
    {ℓ b : ℕ} {η : ℝ} (hη : 0 ≤ η) (hBS : ∀ i < ℓ, B i ⊆ S)
    (hBd : ∀ i < ℓ, ∀ j < ℓ, i ≠ j → Disjoint (B i) (B j)) (hb : ∀ i < ℓ, b ≤ (B i).card)
    (hBc : ∀ i < ℓ, (Gᶜ.induce (B i : Set V)).Connected)
    (hsp : ∀ i < ℓ, ∀ j < ℓ, i ≠ j → Complete G (B i) (B j) ∨
      ∀ v ∈ B i, (((B j).filter (G.Adj v)).card : ℝ) ≤ η * b)
    {v : V} (hv : v ∈ S) (hvB : ∀ i < ℓ, v ∉ B i) :
    ∃ T ⊆ S, (T.card : ℝ) = ((range ℓ).filter fun i => Mixed G v (B i)).card * b ∧
      ∀ u ∈ T, ((T.filter (G.Adj u)).card : ℝ) ≤
        b + ((range ℓ).filter fun i => Mixed G v (B i)).card * (η * b) := by
  set R := (range ℓ).filter fun i => Mixed G v (B i) with hR
  have hRm : ∀ {i}, i ∈ R ↔ i < ℓ ∧ Mixed G v (B i) := by
    intro i; rw [hR, mem_filter, mem_range]
  -- two mixed blocks are not complete: a house
  have hnc : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → ¬ Complete G (B i) (B j) := by
    intro i hi j hj hij hc
    obtain ⟨hi, ⟨a, ha, hva⟩, ⟨z, hz, hvz⟩⟩ := hRm.mp hi
    obtain ⟨hj, ⟨a', ha', hva'⟩, ⟨z', hz', hvz'⟩⟩ := hRm.mp hj
    obtain ⟨wi, hwi, zi, hzi, e1, n1, c1⟩ := exists_mixed_nonadj G (B i) (hBc i hi) ha hz hva hvz
    obtain ⟨wj, hwj, zj, hzj, e2, n2, c2⟩ :=
      exists_mixed_nonadj G (B j) (hBc j hj) ha' hz' hva' hvz'
    have hS' := hBS i hi
    have hS'' := hBS j hj
    exact not_freeOn_house G S hS (v := wi) (a := zi) (u := v) (w := wj) (z := zj)
      (hS' hwi) (hS' hzi) hv (hS'' hwj) (hS'' hzj) c1.ne
      (fun h => hvB i hi (h ▸ hzi)) (fun h => hvB j hj (h ▸ hzj)) c2
      e1.symm (hc _ hwi _ hwj) (hc _ hwi _ hzj) (hc _ hzi _ hwj) (hc _ hzi _ hzj) e2
      ((compl_adj G _ _).mp c1).2 (fun h => n1 h.symm) n2
  have hex : ∀ i, i < ℓ → ∃ B' ⊆ B i, B'.card = b := fun i hi => exists_subset_card_eq (hb i hi)
  choose! B' hB'B hB'c using hex
  have hRl : ∀ i ∈ R, i < ℓ := fun i hi => (hRm.mp hi).1
  have hdisj : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (B' i) (B' j) := fun i hi j hj hij =>
    ((hBd i (hRl i hi) j (hRl j hj) hij).mono (hB'B i (hRl i hi)) (hB'B j (hRl j hj)))
  refine ⟨R.biUnion B', fun x hx => ?_, ?_, fun u hu => ?_⟩
  · obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
    exact hBS i (hRl i hi) (hB'B i (hRl i hi) hx)
  · rw [card_biUnion (fun i hi j hj hij => hdisj i hi j hj hij)]
    rw [sum_congr rfl fun i hi => hB'c i (hRl i hi)]
    simp
  · obtain ⟨i, hi, hui⟩ := mem_biUnion.mp hu
    have hfil : (R.biUnion B').filter (G.Adj u) = R.biUnion fun j => (B' j).filter (G.Adj u) := by
      ext x; simp only [mem_filter, mem_biUnion]; constructor
      · rintro ⟨⟨j, hj, hx⟩, h⟩; exact ⟨j, hj, hx, h⟩
      · rintro ⟨j, hj, hx, h⟩; exact ⟨⟨j, hj, hx⟩, h⟩
    rw [hfil]
    have h1 : (((R.biUnion fun j => (B' j).filter (G.Adj u))).card : ℝ) ≤
        ∑ j ∈ R, (((B' j).filter (G.Adj u)).card : ℝ) := by exact_mod_cast card_biUnion_le
    rw [← add_sum_erase R _ hi] at h1
    have h2 : (((B' i).filter (G.Adj u)).card : ℝ) ≤ b := by
      rw [← hB'c i (hRl i hi)]; exact_mod_cast card_filter_le _ _
    have h3 : ∀ j ∈ R.erase i, (((B' j).filter (G.Adj u)).card : ℝ) ≤ η * b := by
      intro j hj
      have hji := ne_of_mem_erase hj
      have hj' := mem_of_mem_erase hj
      rcases hsp i (hRl i hi) j (hRl j hj') (Ne.symm hji) with h | h
      · exact absurd h (hnc i hi j hj' (Ne.symm hji))
      · have := h u (hB'B i (hRl i hi) hui)
        have : (((B' j).filter (G.Adj u)).card : ℝ) ≤ ((B j).filter (G.Adj u)).card := by
          exact_mod_cast card_le_card (filter_subset_filter _ (hB'B j (hRl j hj')))
        linarith
    have h4 := sum_le_sum h3
    rw [sum_const, nsmul_eq_mul] at h4
    have h5 : ((R.erase i).card : ℝ) ≤ R.card := by exact_mod_cast card_erase_le
    have h6 : ((R.erase i).card : ℝ) * (η * b) ≤ R.card * (η * b) :=
      mul_le_mul_of_nonneg_right h5 (by positivity)
    linarith

set_option maxHeartbeats 1000000 in
/-- (7.1) A `y`-sparse (max degree) house-free set has a polynomially large subset with max
degree `y^(2d)`, or a complete blockade of `≥ 1/y` blocks of polynomial size, or an anticomplete
pair `X, Y` with `|X| ≥ y^(33d³)|S|` and `|Y| ≥ (1-3y)|S|`. -/
theorem lemma71 : ∃ d : ℕ, 40 ≤ d ∧ ∀ {y : ℝ}, 0 < y → y < 1 / 2 →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V),
      FreeOn house G S → MaxSparse G y S →
      (∃ T ⊆ S, y ^ (30 * d ^ 3) * S.card ≤ T.card ∧ MaxSparse G (y ^ (2 * d)) T) ∨
      (∃ k : ℕ, 1 / y ≤ k ∧ ∃ B, IsBlk B k (y ^ (33 * d ^ 3) * S.card) S ∧
        CompleteBlk G B k) ∨
      ∃ X ⊆ S, ∃ Y ⊆ S, Disjoint X Y ∧ y ^ (33 * d ^ 3) * S.card ≤ X.card ∧
        (1 - 3 * y) * S.card ≤ Y.card ∧ Anticomplete G Y X := by
  obtain ⟨d, hd40, h62⟩ := lemma62
  refine ⟨d, hd40, ?_⟩
  intro y hy hy2 V _ _ G S hS hsp
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hy1 : y < 1 := by linarith
  have hS0 : (0:ℝ) ≤ S.card := by positivity
  have hyp : ∀ n : ℕ, y ^ n ≤ (1 / 2) ^ n := fun n => pow_le_pow_left₀ hy.le hy2.le n
  have hyle1 : ∀ n : ℕ, y ^ n ≤ 1 := fun n => pow_le_one₀ hy.le hy1.le
  have hd3 : d ≤ d ^ 3 := Nat.le_self_pow (by norm_num) d
  have hdE1 : (2 * d + 1) * 3 + (2 * d + 1) + 14 ≤ 3 * d * d := by nlinarith
  have hdE2 : 30 * d ^ 3 + 2 + 3 ≤ 33 * d ^ 3 := by omega
  have hdE3 : (2 * d + 1) + 1 + 4 ≤ 30 * d ^ 3 := by omega
  have hdE4 : 30 * d ^ 3 + 1 + 2 ≤ 33 * d ^ 3 := by omega
  set w : ℝ := y ^ (30 * d ^ 3) * S.card with hw
  -- a small `S` gives (i) with a single vertex
  have hw1 : 1 ≤ w := by
    by_contra hlt
    push_neg at hlt
    rcases S.eq_empty_or_nonempty with hSe | ⟨v, hv⟩
    · exact h1 ⟨S, subset_rfl, by rw [hw, hSe]; simp, fun x hx => by simp [hSe] at hx⟩
    · refine h1 ⟨{v}, singleton_subset_iff.mpr hv, ?_, fun x hx => ?_⟩
      · rw [card_singleton, Nat.cast_one]; linarith
      · rw [mem_singleton] at hx
        subst hx
        have : ({x} : Finset V).filter (G.Adj x) = ∅ := by
          ext z
          simp only [mem_filter, mem_singleton, notMem_empty, iff_false, not_and]
          rintro rfl
          exact G.irrefl
        rw [this, card_empty, Nat.cast_zero]
        positivity
  -- 6.2 with `ε = y^(3d)`
  set ε : ℝ := y ^ (3 * d) with hε
  have hε0 : 0 < ε := by positivity
  have hεy : ε ≤ y := by
    have := pow_le_pow_of_le_one hy.le hy1.le (show 1 ≤ 3 * d by omega)
    rwa [pow_one] at this
  have hcard : (1 / ε) ^ (10 * d ^ 2) ≤ (S.card : ℝ) := by
    rw [hε, one_div_pow, ← pow_mul, show 3 * d * (10 * d ^ 2) = 30 * d ^ 3 by ring,
      div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨k₀, hk₀, A, hA, hAc⟩ := h62 hε0 (by linarith) G S hS hcard
  have hwA : ε ^ (10 * d ^ 2) * S.card = w := by
    rw [hε, ← pow_mul, show 3 * d * (10 * d ^ 2) = 30 * d ^ 3 by ring]
  rw [hwA] at hA
  -- parameters
  set k₁ : ℕ := ⌈1 / y⌉₊ with hk₁
  set ρ : ℕ := ⌈2 * (1 / y) ^ (2 * d)⌉₊ with hρ
  set ℓ : ℕ := ρ * k₁ with hℓ
  have hk1a : 1 / y ≤ k₁ := Nat.le_ceil _
  have hk1y : 1 ≤ (k₁ : ℝ) * y := by rw [div_le_iff₀ hy] at hk1a; linarith
  have hk1y2 : (k₁ : ℝ) * y ≤ 2 := by
    have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 1 / y by positivity)
    rw [← hk₁] at this
    have h' : (k₁ : ℝ) * y < (1 / y + 1) * y := mul_lt_mul_of_pos_right this hy
    rw [add_mul, one_div_mul_cancel hy.ne'] at h'
    linarith
  have hk12 : 2 ≤ k₁ := by
    have : (2:ℝ) < k₁ := by
      have : (2:ℝ) < 1 / y := by rw [lt_div_iff₀ hy]; linarith
      linarith
    exact_mod_cast this.le
  have hyd : (1 / y) ^ (2 * d) * y ^ (2 * d) = 1 := by
    rw [← mul_pow, one_div_mul_cancel hy.ne', one_pow]
  have hρa : 2 ≤ (ρ : ℝ) * y ^ (2 * d) := by
    have := Nat.le_ceil (2 * (1 / y) ^ (2 * d))
    rw [← hρ] at this
    have h' := mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ y ^ (2 * d))
    rw [mul_assoc, hyd] at h'
    linarith
  have hρb : (ρ : ℝ) * y ^ (2 * d) ≤ 3 := by
    have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 2 * (1 / y) ^ (2 * d) by positivity)
    rw [← hρ] at this
    have h' := mul_le_mul_of_nonneg_right this.le (by positivity : (0:ℝ) ≤ y ^ (2 * d))
    rw [add_mul, mul_assoc, hyd, one_mul] at h'
    linarith [hyle1 (2 * d)]
  have hℓy : (ℓ : ℝ) * y ^ (2 * d + 1) ≤ 6 := by
    rw [hℓ, Nat.cast_mul, pow_succ]
    have : (ρ : ℝ) * k₁ * (y ^ (2 * d) * y) = (ρ * y ^ (2 * d)) * (k₁ * y) := by ring
    rw [this]
    have h0 : (0:ℝ) ≤ ρ * y ^ (2 * d) := by positivity
    calc (ρ * y ^ (2 * d)) * (k₁ * y) ≤ 3 * 2 :=
          mul_le_mul hρb hk1y2 (by positivity) (by norm_num)
      _ = 6 := by norm_num
  have hρℓ : (ρ : ℝ) ≤ ℓ * y := by
    rw [hℓ, Nat.cast_mul, mul_assoc]
    have : (0:ℝ) ≤ ρ := by positivity
    exact le_mul_of_one_le_right this hk1y
  have hρ1 : 1 ≤ ρ := by
    have : (0:ℝ) < ρ := by
      by_contra h; push_neg at h
      have : (ρ : ℝ) * y ^ (2 * d) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    exact_mod_cast this
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ]; exact Nat.mul_pos hρ1 (by omega)
  have hℓ0 : (0:ℝ) < ℓ := by exact_mod_cast hℓ1
  have hρy : 4 ≤ (ρ : ℝ) * y := by
    have e : y ^ (2 * d) = y * y ^ (2 * d - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h' := hyp (2 * d - 1)
    have h'' : (1 / 2 : ℝ) ^ (2 * d - 1) ≤ 1 / 2 := by
      have := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
        (show 1 ≤ 2 * d - 1 by omega)
      rwa [pow_one] at this
    rw [e, ← mul_assoc] at hρa
    have h0 : (0:ℝ) ≤ ρ * y := by positivity
    have := mul_le_mul_of_nonneg_left (h'.trans h'') h0
    linarith
  -- `ℓ ≤ k₀`
  have hℓk : ℓ ≤ k₀ := by
    have e : y ^ (3 * d) = y ^ (2 * d + 1) * y ^ (d - 1) := by rw [← pow_add]; congr 1; omega
    have h39 : y ^ (d - 1) ≤ 1 / 6 := by
      have := pow_le_pow_of_le_one hy.le hy1.le (show 3 ≤ d - 1 by omega)
      have h3' : y ^ 3 ≤ 1 / 8 := by have := hyp 3; norm_num at this ⊢; linarith
      linarith
    have h1' : (ℓ : ℝ) * ε ≤ 1 := by
      rw [hε, e, ← mul_assoc]
      calc (ℓ * y ^ (2 * d + 1)) * y ^ (d - 1) ≤ 6 * (1 / 6) :=
            mul_le_mul hℓy h39 (by positivity) (by norm_num)
        _ = 1 := by norm_num
    have : (ℓ : ℝ) ≤ k₀ := by
      rw [div_le_iff₀ hε0] at hk₀
      exact le_of_mul_le_mul_right (h1'.trans hk₀) hε0
    exact_mod_cast this
  -- the chunk size `m`
  set m : ℕ := ⌈w⌉₊ with hmdef
  have hmw : w ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) ≤ 2 * w := by
    have := Nat.ceil_lt_add_one (show 0 ≤ w by linarith)
    rw [← hmdef] at this
    linarith
  have hm1 : 1 ≤ m := by
    have : (1:ℝ) ≤ m := hw1.trans hmw
    exact_mod_cast this
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
  have hmA : ∀ i < ℓ, m ≤ (A i).card := fun i hi =>
    Nat.ceil_le.mpr (hA.card i (lt_of_lt_of_le hi hℓk))
  -- `δ = ε^d` and `τ`
  set δ : ℝ := ε ^ d with hδ
  set τ : ℝ := y ^ (2 * d + 1) / 8 with hτdef
  have hδ0 : 0 < δ := by positivity
  have hτ : 8 * (ℓ : ℝ) ^ 3 * δ ≤ τ := by
    obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le
      hdE1
    have e : δ = (y ^ (2 * d + 1)) ^ 3 * y ^ (2 * d + 1) * y ^ 14 * y ^ E := by
      rw [hδ, hε, ← pow_mul, hE, pow_add, pow_add, pow_add, pow_mul]
    rw [e]
    have hq := hℓy
    have hq0 : (0:ℝ) ≤ ℓ * y ^ (2 * d + 1) := by positivity
    have hq3 : ((ℓ : ℝ) * y ^ (2 * d + 1)) ^ 3 ≤ 6 ^ 3 := pow_le_pow_left₀ hq0 hq 3
    have h14 : y ^ 14 ≤ (1 / 2) ^ 14 := hyp 14
    have hE1 := hyle1 E
    have hY0 : (0:ℝ) ≤ y ^ (2 * d + 1) := by positivity
    have hy14 : (0:ℝ) ≤ y ^ 14 := by positivity
    have hyE : (0:ℝ) ≤ y ^ E := by positivity
    calc 8 * (ℓ : ℝ) ^ 3 * ((y ^ (2 * d + 1)) ^ 3 * y ^ (2 * d + 1) * y ^ 14 * y ^ E)
        = 8 * ((ℓ : ℝ) * y ^ (2 * d + 1)) ^ 3 * y ^ (2 * d + 1) * (y ^ 14 * y ^ E) := by ring
      _ ≤ 8 * 6 ^ 3 * y ^ (2 * d + 1) * ((1 / 2) ^ 14 * 1) := by
          gcongr
      _ ≤ y ^ (2 * d + 1) / 8 := by linarith
  have hAδ : ∀ i < ℓ, ∀ j < ℓ, i ≠ j → Complete G (A i) (A j) ∨
      (cross G (A i) (A j) : ℝ) ≤ δ * (A i).card * (A j).card := fun i hi j hj hij =>
    hAc i (lt_of_lt_of_le hi hℓk) j (lt_of_lt_of_le hj hℓk) hij
  have hAS : ∀ i < ℓ, A i ⊆ S := fun i hi => hA.sub i (lt_of_lt_of_le hi hℓk)
  rcases claim711 G S A hm1 hk12 hAS hmA hδ0 hτ hAδ with ⟨B, hB, hBc⟩ | ⟨B, hB, hBsp⟩
  · -- (ii)
    refine h2 ⟨k₁, hk1a, B, hB.mono subset_rfl ?_, hBc⟩
    obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hdE2
    have hk0 : (0:ℝ) < 2 * (k₁ : ℝ) ^ 2 := by
      have : (0:ℝ) < k₁ := by exact_mod_cast (show 0 < k₁ by omega)
      positivity
    rw [le_div_iff₀ hk0, hE, pow_add, pow_add, pow_add]
    have h3' : y ^ 3 ≤ 1 / 8 := by have := hyp 3; norm_num at this ⊢; linarith
    have hk2 : 2 * (k₁ : ℝ) ^ 2 * y ^ 2 ≤ 8 := by
      calc 2 * (k₁ : ℝ) ^ 2 * y ^ 2 = 2 * (k₁ * y) ^ 2 := by ring
        _ ≤ 2 * 2 ^ 2 := by gcongr
        _ = 8 := by norm_num
    have hE1 := hyle1 E
    have : y ^ (30 * d ^ 3) * y ^ 2 * y ^ 3 * y ^ E * S.card * (2 * (k₁ : ℝ) ^ 2)
        = w * (2 * (k₁ : ℝ) ^ 2 * y ^ 2) * y ^ 3 * y ^ E := by rw [hw]; ring
    rw [this]
    have hw0 : 0 ≤ w := by linarith
    calc w * (2 * (k₁ : ℝ) ^ 2 * y ^ 2) * y ^ 3 * y ^ E ≤ w * 8 * (1 / 8) * 1 := by
          gcongr
      _ = w := by ring
      _ ≤ m := hmw
  -- (Claim 7.1.2) blocks `B i`: few mixed blocks for every vertex outside them
  set b : ℕ := ⌈m * y / 4⌉₊ with hbdef
  have hbm : (m : ℝ) * y / 4 ≤ b := Nat.le_ceil _
  have hbB : ∀ i < ℓ, b ≤ (B i).card := by
    intro i hi
    apply Nat.ceil_le.mpr
    obtain ⟨-, -, h, -, -⟩ := hB i hi
    calc (m : ℝ) * y / 4 ≤ (2 * k₁ * (B i).card) * y / 4 := by gcongr
      _ = (k₁ * y) * (B i).card / 2 := by ring
      _ ≤ 2 * (B i).card / 2 := by gcongr
      _ = (B i).card := by ring
  set η : ℝ := y ^ (2 * d) / 2 with hη
  have hBS : ∀ i < ℓ, B i ⊆ S := fun i hi => (hB i hi).1.trans (hAS i hi)
  have hBd : ∀ i < ℓ, ∀ j < ℓ, i ≠ j → Disjoint (B i) (B j) := fun i hi j hj hij =>
    (hA.disj i (lt_of_lt_of_le hi hℓk) j (lt_of_lt_of_le hj hℓk) hij).mono (hB i hi).1 (hB j hj).1
  have hsp' : ∀ i < ℓ, ∀ j < ℓ, i ≠ j → Complete G (B i) (B j) ∨
      ∀ v ∈ B i, (((B j).filter (G.Adj v)).card : ℝ) ≤ η * b := by
    intro i hi j hj hij
    rcases hBsp i hi j hj hij with h | h
    · exact Or.inl h
    · right
      intro v hv
      have := h v hv
      have e : τ * m = η * (m * y / 4) := by rw [hτdef, hη, pow_succ]; ring
      have : η * (m * y / 4) ≤ η * b := mul_le_mul_of_nonneg_left hbm (by positivity)
      linarith
  have hfew : ∀ v ∈ S, (∀ i < ℓ, v ∉ B i) →
      ((range ℓ).filter fun i => Mixed G v (B i)).card < ρ := by
    intro v hv hvB
    by_contra hge
    push_neg at hge
    obtain ⟨T, hTS, hTc, hTd⟩ := claim712 G S hS B (by positivity) hBS hBd hbB
      (fun i hi => (hB i hi).2.2.2.2) hsp' hv hvB
    set r := ((range ℓ).filter fun i => Mixed G v (B i)).card
    have hr : (ρ : ℝ) ≤ r := by exact_mod_cast hge
    have hb0 : (0:ℝ) ≤ b := by positivity
    refine h1 ⟨T, hTS, ?_, fun u hu => ?_⟩
    · rw [hTc]
      have hwb : w ≤ ρ * b := by
        have hw0 : 0 ≤ w := by linarith
        calc w = w * 1 := by ring
          _ ≤ w * (ρ * y / 4) := mul_le_mul_of_nonneg_left (by linarith) hw0
          _ = ρ * (w * y / 4) := by ring
          _ ≤ ρ * (m * y / 4) := by gcongr
          _ ≤ ρ * b := by gcongr
      calc y ^ (30 * d ^ 3) * S.card = w := rfl
        _ ≤ ρ * b := hwb
        _ ≤ r * b := mul_le_mul_of_nonneg_right hr hb0
    · have := hTd u hu
      rw [hTc]
      have hrr : 2 ≤ (r : ℝ) * y ^ (2 * d) :=
        hρa.trans (mul_le_mul_of_nonneg_right hr (by positivity))
      rw [hη] at this
      have := mul_le_mul_of_nonneg_right hrr hb0
      linarith
  -- counting: a block with few mixed outside vertices
  set Bo := S.filter fun v => ∀ i < ℓ, v ∉ B i with hBo
  have hcount : ∑ i ∈ range ℓ, (Bo.filter fun v => Mixed G v (B i)).card =
      ∑ v ∈ Bo, ((range ℓ).filter fun i => Mixed G v (B i)).card := by
    simp only [card_filter]
    exact sum_comm
  have hcount2 : (∑ i ∈ range ℓ, ((Bo.filter fun v => Mixed G v (B i)).card : ℝ)) ≤
      ∑ i ∈ range ℓ, ((ρ : ℝ) * Bo.card / ℓ) := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hℓ0.ne']
    have : ∑ v ∈ Bo, ((range ℓ).filter fun i => Mixed G v (B i)).card ≤ ∑ v ∈ Bo, ρ :=
      sum_le_sum fun v hv => by
        rw [hBo, mem_filter] at hv
        exact (hfew v hv.1 hv.2).le
    rw [sum_const, smul_eq_mul, ← hcount] at this
    have : ((∑ i ∈ range ℓ, (Bo.filter fun v => Mixed G v (B i)).card : ℕ) : ℝ) ≤ Bo.card * ρ := by
      exact_mod_cast this
    push_cast at this
    linarith
  obtain ⟨i, hi, hmix⟩ := exists_le_of_sum_le ⟨0, mem_range.mpr (by omega)⟩ hcount2
  rw [mem_range] at hi
  set Mx := Bo.filter fun v => Mixed G v (B i) with hMx
  have hBoS : (Bo.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card (filter_subset _ _)
  have hMxc : (Mx.card : ℝ) ≤ y * S.card := by
    have : (ρ : ℝ) * Bo.card / ℓ ≤ y * Bo.card := by
      rw [div_le_iff₀ hℓ0]
      have := mul_le_mul_of_nonneg_right hρℓ (by positivity : (0:ℝ) ≤ Bo.card)
      linarith
    have := mul_le_mul_of_nonneg_left hBoS hy.le
    linarith
  obtain ⟨x₀, hx₀⟩ := (hB i hi).2.2.2.1
  set Y := Bo.filter fun v => ∀ a ∈ B i, ¬ G.Adj v a with hY
  have hcover : Bo ⊆ Y ∪ Mx ∪ S.filter (G.Adj x₀) := by
    intro v hv
    have hvS : v ∈ S := (mem_filter.mp hv).1
    by_cases h0 : ∀ a ∈ B i, ¬ G.Adj v a
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hv, h0⟩))
    · push_neg at h0
      by_cases h1' : ∃ z ∈ B i, ¬ G.Adj v z
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hv, h0, h1'⟩))
      · push_neg at h1'
        exact mem_union_right _ (mem_filter.mpr ⟨hvS, (h1' x₀ hx₀).symm⟩)
  have hN : (((S.filter (G.Adj x₀)).card : ℝ)) ≤ y * S.card := hsp x₀ (hBS i hi hx₀)
  have hBoY : (Bo.card : ℝ) ≤ Y.card + Mx.card + (S.filter (G.Adj x₀)).card := by
    have a1 := card_le_card hcover
    have a2 := card_union_le (Y ∪ Mx) (S.filter (G.Adj x₀))
    have a3 := card_union_le Y Mx
    have : Bo.card ≤ Y.card + Mx.card + (S.filter (G.Adj x₀)).card := by omega
    exact_mod_cast this
  -- the blocks are small: `|S ∖ Bo| ≤ ℓ m ≤ y |S|`
  have hℓm : (ℓ : ℝ) * m ≤ y * S.card := by
    obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hdE3
    have e : w = y ^ (2 * d + 1) * y * y ^ 4 * y ^ E * S.card := by
      rw [hw, hE, pow_add, pow_add, pow_add, pow_one]
    have h4 : y ^ 4 ≤ 1 / 16 := by have := hyp 4; norm_num at this ⊢; linarith
    have hE1 := hyle1 E
    have hq0 : (0:ℝ) ≤ ℓ * y ^ (2 * d + 1) := by positivity
    calc (ℓ : ℝ) * m ≤ ℓ * (2 * w) := mul_le_mul_of_nonneg_left hm2 hℓ0.le
      _ = 2 * (ℓ * y ^ (2 * d + 1)) * y * y ^ 4 * y ^ E * S.card := by rw [e]; ring
      _ ≤ 2 * 6 * y * (1 / 16) * 1 * S.card := by gcongr
      _ ≤ y * S.card := by have := mul_nonneg hy.le hS0; linarith
  have hSBo : (S.card : ℝ) ≤ Bo.card + ℓ * m := by
    have hsplit := card_filter_add_card_filter_not (s := S) (fun v => ∀ i < ℓ, v ∉ B i)
    have hsub : S.filter (fun v => ¬ ∀ i < ℓ, v ∉ B i) ⊆ (range ℓ).biUnion B := by
      intro v hv
      simp only [mem_filter, not_forall, not_not] at hv
      obtain ⟨-, j, hj, hvj⟩ := hv
      exact mem_biUnion.mpr ⟨j, mem_range.mpr hj, hvj⟩
    have h1' := (card_le_card hsub).trans card_biUnion_le
    have h2' : ∑ j ∈ range ℓ, (B j).card ≤ ∑ j ∈ range ℓ, m :=
      sum_le_sum fun j hj => (hB j (mem_range.mp hj)).2.1
    rw [sum_const, card_range, smul_eq_mul] at h2'
    have : S.card ≤ Bo.card + ℓ * m := by rw [hBo]; omega
    exact_mod_cast this
  refine h3 ⟨B i, hBS i hi, Y, (filter_subset _ _).trans (filter_subset _ _), ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro a ha haY
    exact (mem_filter.mp (mem_filter.mp haY).1).2 i hi ha
  · obtain ⟨E, hE⟩ := Nat.exists_eq_add_of_le hdE4
    have h2' : y ^ 2 ≤ 1 / 4 := by have := hyp 2; norm_num at this ⊢; linarith
    have hE1 := hyle1 E
    have hBi : (m : ℝ) * y / 4 ≤ (B i).card := hbm.trans (by exact_mod_cast hbB i hi)
    have : y ^ (33 * d ^ 3) * S.card ≤ w * y / 4 := by
      rw [hE, pow_add, pow_add, pow_add, pow_one, hw]
      have h0 : (0:ℝ) ≤ y ^ (30 * d ^ 3) * y * S.card := by positivity
      calc y ^ (30 * d ^ 3) * y * y ^ 2 * y ^ E * S.card
          = (y ^ (30 * d ^ 3) * y * S.card) * y ^ 2 * y ^ E := by ring
        _ ≤ (y ^ (30 * d ^ 3) * y * S.card) * (1 / 4) * 1 := by gcongr
        _ = y ^ (30 * d ^ 3) * S.card * y / 4 := by ring
    have : w * y / 4 ≤ m * y / 4 := by gcongr
    linarith
  · linarith
  · intro a ha b' hb'
    exact (mem_filter.mp ha).2 b' hb'

/-- `(1 - 3s)^n ≥ 1/64` when `s ≤ 1/64` and `n s ≤ 1` (the last block of a chain of at most
`1/s` steps, each keeping a `1 - 3s` fraction; via `(1-3s)⁻¹ ≤ 1 + 4s ≤ exp (4s)` and
`exp 4 ≤ 64`). -/
theorem inv64_le_one_sub_pow {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 64) (n : ℕ)
    (hn : (n : ℝ) * s ≤ 1) : 1 / 64 ≤ (1 - 3 * s) ^ n := by
  have h1 : 0 < 1 - 3 * s := by linarith
  have h2 : 1 ≤ (1 - 3 * s) * exp (4 * s) := by
    have := add_one_le_exp (4 * s)
    calc (1:ℝ) ≤ (1 - 3 * s) * (4 * s + 1) := by nlinarith
      _ ≤ (1 - 3 * s) * exp (4 * s) := mul_le_mul_of_nonneg_left this h1.le
  have h4 : 1 ≤ (1 - 3 * s) ^ n * exp (n * (4 * s)) := by
    have := one_le_pow₀ (n := n) h2
    rwa [mul_pow, ← Real.exp_nat_mul] at this
  have h5 : exp (n * (4 * s)) ≤ exp 4 := exp_le_exp.mpr (by nlinarith)
  have h6 : exp 4 ≤ 64 := by
    have he := Real.exp_one_lt_d9
    have : exp 4 = exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc exp 1 ^ 4 ≤ (2.7182818286 : ℝ) ^ 4 := pow_le_pow_left₀ (exp_pos 1).le he.le 4
      _ ≤ 64 := by norm_num
  have h7 : 0 ≤ (1 - 3 * s) ^ n := by positivity
  have h8 : 1 ≤ (1 - 3 * s) ^ n * 64 :=
    h4.trans (mul_le_mul_of_nonneg_left (h5.trans h6) h7)
  linarith

/-- (7.2) A `y`-sparse house-free set has a polynomially large `y^d`-sparse subset, or a
complete or anticomplete blockade of `≥ √(1/y)` blocks of size `y^(18d³)|S|`. -/
theorem lemma72 : ∃ d : ℕ, 40 ≤ d ∧ ∀ {y : ℝ}, 0 < y → y ≤ 4⁻¹ ^ 6 →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V),
      FreeOn house G S → MaxSparse G y S →
      (∃ T ⊆ S, y ^ (16 * d ^ 3) * S.card ≤ T.card ∧ MaxSparse G (y ^ d) T) ∨
      ∃ k : ℕ, √(1 / y) ≤ k ∧ ∃ B, IsBlk B k (y ^ (18 * d ^ 3) * S.card) S ∧
        (CompleteBlk G B k ∨ AntiBlk G B k) := by
  obtain ⟨d, hd40, h71⟩ := lemma71
  refine ⟨d, hd40, ?_⟩
  intro y hy hy6 V _ _ G S hS hsp
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hS0 : (0:ℝ) ≤ S.card := by positivity
  set s := √y with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hy
  have hss : s * s = y := Real.mul_self_sqrt hy.le
  have hy4096 : y ≤ 1 / 4096 := by norm_num at hy6; linarith
  have hs64 : s ≤ 1 / 64 := by
    by_contra h
    push_neg at h
    nlinarith
  have hy64 : 64 * y ≤ s := by rw [← hss]; nlinarith
  have hy1 : y < 1 := by linarith
  have hsqrt : √(1 / y) = 1 / s := by rw [hs, one_div, Real.sqrt_inv, one_div]
  have hs2 : ∀ n : ℕ, s ^ (2 * n) = y ^ n := fun n => by rw [pow_mul, sq, hss]
  have hd3 : 1 ≤ d ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hyd3 : y ^ (d ^ 3) ≤ 1 / 64 := by
    have := pow_le_pow_of_le_one hy.le hy1.le hd3
    rw [pow_one] at this
    linarith
  let P : ℕ → Prop := fun n => ∃ B : ℕ → Finset V, (∀ i ≤ n, B i ⊆ S) ∧
    (∀ i ≤ n, ∀ j ≤ n, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i < n, y ^ (18 * d ^ 3) * S.card ≤ (B i).card) ∧
    (1 - 3 * s) ^ n * S.card ≤ (B n).card ∧
    (∀ i j, i < j → j ≤ n → Anticomplete G (B i) (B j))
  set N := ⌈1 / s⌉₊ with hN
  have hP : ∀ n ≤ N, P n := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun _ => S, fun _ _ => subset_refl _, fun i hi j hj hij => by omega,
        fun i hi => by omega, by simp, fun i j hij hj => by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨B, hsub, hdisj, hcB, hlast, hanB⟩ := ih (by omega)
      have hns : (n : ℝ) * s ≤ 1 := by
        have : (n : ℝ) < 1 / s := Nat.lt_ceil.mp (by omega)
        rw [lt_div_iff₀ hs0] at this
        linarith
      have hBn : S.card / 64 ≤ ((B n).card : ℝ) := by
        have := mul_le_mul_of_nonneg_right (inv64_le_one_sub_pow hs0 hs64 n hns) hS0
        linarith
      have hsub_n := hsub n le_rfl
      have hspn : MaxSparse G s (B n) := hsp.sub hsub_n (by nlinarith)
      have hyS : ∀ e : ℕ, y ^ (e + d ^ 3) * S.card ≤ y ^ e * (B n).card := by
        intro e
        rw [pow_add]
        have h0 : (0:ℝ) ≤ y ^ e := by positivity
        calc y ^ e * y ^ (d ^ 3) * S.card = y ^ e * (y ^ (d ^ 3) * S.card) := by ring
          _ ≤ y ^ e * (1 / 64 * S.card) := by gcongr
          _ ≤ y ^ e * (B n).card := by gcongr; linarith
      rcases h71 hs0 (by linarith) G (B n) (hS.mono hsub_n) hspn with ⟨T, hT, hTc, hTsp⟩ |
          ⟨k, hk, D, hD, hDc⟩ | ⟨X, hX, Y, hY, hXY, hXc, hYc, hYX⟩
      · refine absurd ⟨T, hT.trans hsub_n, ?_, ?_⟩ h1
        · have e : s ^ (30 * d ^ 3) = y ^ (15 * d ^ 3) := by
            rw [show 30 * d ^ 3 = 2 * (15 * d ^ 3) by ring, hs2]
          rw [e] at hTc
          have := hyS (15 * d ^ 3)
          rw [show 15 * d ^ 3 + d ^ 3 = 16 * d ^ 3 by ring] at this
          linarith
        · rwa [hs2] at hTsp
      · refine absurd ⟨k, by rw [hsqrt]; exact hk, D, hD.mono hsub_n ?_, Or.inl hDc⟩ h2
        have e : y ^ (17 * d ^ 3) ≤ s ^ (33 * d ^ 3) := by
          rw [← hs2, show 2 * (17 * d ^ 3) = 34 * d ^ 3 by ring]
          exact pow_le_pow_of_le_one hs0.le (by linarith) (by omega)
        have := hyS (17 * d ^ 3)
        rw [show 17 * d ^ 3 + d ^ 3 = 18 * d ^ 3 by ring] at this
        have : y ^ (17 * d ^ 3) * (B n).card ≤ s ^ (33 * d ^ 3) * (B n).card := by gcongr
        linarith
      · have hXc' : y ^ (18 * d ^ 3) * S.card ≤ X.card := by
          have e : y ^ (17 * d ^ 3) ≤ s ^ (33 * d ^ 3) := by
            rw [← hs2, show 2 * (17 * d ^ 3) = 34 * d ^ 3 by ring]
            exact pow_le_pow_of_le_one hs0.le (by linarith) (by omega)
          have := hyS (17 * d ^ 3)
          rw [show 17 * d ^ 3 + d ^ 3 = 18 * d ^ 3 by ring] at this
          have : y ^ (17 * d ^ 3) * (B n).card ≤ s ^ (33 * d ^ 3) * (B n).card := by gcongr
          linarith
        refine ⟨fun i => if i < n then B i else if i = n then X else Y, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          by_cases h : i < n
          · simp only [h, if_true]; exact hsub i h.le
          · by_cases h' : i = n
            · dsimp only; rw [if_neg h, if_pos h']; exact hX.trans hsub_n
            · dsimp only; rw [if_neg h, if_neg h']; exact hY.trans hsub_n
        · have key : ∀ i ≤ n + 1, ∀ j ≤ n + 1, i < j →
              Disjoint (if i < n then B i else if i = n then X else Y)
                (if j < n then B j else if j = n then X else Y) := by
            intro i hi j hj hij
            by_cases h : j < n
            · simp only [show i < n by omega, h, if_true]
              exact hdisj i (by omega) j (by omega) (by omega)
            · by_cases hi' : i < n
              · simp only [hi', h, if_true, if_false]
                have hd := hdisj i (by omega) n le_rfl (by omega)
                split_ifs
                · exact hd.mono_right hX
                · exact hd.mono_right hY
              · rw [if_neg hi', if_neg h, if_pos (show i = n by omega),
                  if_neg (show j ≠ n by omega)]
                exact hXY
          intro i hi j hj hij
          rcases lt_or_gt_of_ne hij with h | h
          · exact key i hi j hj h
          · exact (key j hj i hi h).symm
        · intro i hi
          by_cases h : i < n
          · simp only [h, if_true]; exact hcB i h
          · dsimp only; rw [if_neg h, if_pos (show i = n by omega)]
            exact hXc'
        · simp only [show ¬ n + 1 < n by omega, show n + 1 ≠ n by omega, if_false]
          have h4 : 0 ≤ 1 - 3 * s := by linarith
          calc (1 - 3 * s) ^ (n + 1) * S.card = (1 - 3 * s) * ((1 - 3 * s) ^ n * S.card) := by
                ring
            _ ≤ (1 - 3 * s) * (B n).card := mul_le_mul_of_nonneg_left hlast h4
            _ ≤ Y.card := hYc
        · intro i j hij hj
          by_cases h : j < n
          · simp only [show i < n by omega, h, if_true]; exact hanB i j hij (by omega)
          · by_cases hi' : i < n
            · simp only [hi', h, if_true, if_false]
              have hs := hanB i n hi' le_rfl
              split_ifs
              · exact fun a ha b hb => hs a ha b (hX hb)
              · exact fun a ha b hb => hs a ha b (hY hb)
            · dsimp only
              rw [if_neg hi', if_neg h, if_pos (show i = n by omega),
                if_neg (show j ≠ n by omega)]
              exact fun a ha b hb hab => hYX b hb a ha hab.symm
  obtain ⟨B, hsub, hdisj, hcB, -, hanB⟩ := hP N le_rfl
  refine h2 ⟨N, by rw [hsqrt]; exact Nat.le_ceil _, B, ⟨fun i hi => hsub i hi.le,
    fun i hi j hj => hdisj i hi.le j hj.le, hcB⟩, Or.inr fun i hi j hj hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact hanB i j h hj.le
  · exact fun a ha b hb hab => hanB j i h hi.le b hb a ha hab.symm

/-! ### Section 7: 7.3, 7.4, 1.5, the theorem -/

/-- The first `k'` blocks of a `(k, w)`-blockade, `k' ≤ k`, form a `(k', w)`-blockade. To shorten
a blockade to a prescribed length. -/
theorem IsBlk.trunc {B : ℕ → Finset V} {k k' : ℕ} {w : ℝ} {S : Finset V} (h : IsBlk B k w S)
    (hk : k' ≤ k) : IsBlk B k' w S :=
  ⟨fun i hi => h.sub i (by omega), fun i hi j hj => h.disj i (by omega) j (by omega),
    fun i hi => h.card i (by omega)⟩

/-- A pair `A, B` anticomplete in `Gᶜ` (disjoint) is a complete blockade of length 2 in `G`.
To turn 4.4 applied to the complement into a complete blockade. -/
theorem completeBlk_two_of_anticomplete_compl (G : SimpleGraph V) (A B : Finset V)
    (hAB : Disjoint A B) (hanti : Anticomplete Gᶜ A B) :
    CompleteBlk G (fun i => if i = 0 then A else B) 2 := by
  have hc : Complete G A B := by
    intro a ha b hb
    by_contra h
    exact hanti a ha b hb ((compl_adj G a b).mpr
      ⟨fun hab => Finset.disjoint_left.mp hAB ha (hab ▸ hb), h⟩)
  intro i hi j hj hij
  interval_cases i <;> interval_cases j <;> simp at hij ⊢
  · exact hc
  · exact fun b hb a ha => (hc a ha b hb).symm

/-- (Claim 7.3.1, as a descent) Starting from a `4⁻⁶`-sparse set of size `≥ (4⁻⁶)^t |S|`,
repeated use of 7.2 (outcome (i) replaces `y` by `y^d`) reaches a `y`-sparse set of size
`≥ y^t |S|` with `x^d ≤ y ≤ x`, unless some complete or anticomplete `(k, |S|/k^(2b))`-blockade
with `2 ≤ k ≤ 1/x` exists. The minimal `y` of the paper replaced by induction on the number of
steps. -/
theorem lemma73_descent {d t b : ℕ} (hd : 40 ≤ d) (ht : 36 * d ^ 2 ≤ t)
    (hb : 18 * d ^ 3 + t ≤ b) (G : SimpleGraph V) (S : Finset V) (hS : FreeOn house G S)
    {x : ℝ} (hx : 0 < x) (hx2 : x < 1 / 2)
    (h72 : ∀ {y : ℝ}, 0 < y → y ≤ 4⁻¹ ^ 6 → ∀ F : Finset V, FreeOn house G F →
      MaxSparse G y F →
      (∃ T ⊆ F, y ^ (16 * d ^ 3) * F.card ≤ T.card ∧ MaxSparse G (y ^ d) T) ∨
      ∃ k : ℕ, √(1 / y) ≤ k ∧ ∃ B, IsBlk B k (y ^ (18 * d ^ 3) * F.card) F ∧
        (CompleteBlk G B k ∨ AntiBlk G B k))
    (hno : ¬ ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ 1 / x ∧ ∃ B, IsBlk B k (S.card / (k : ℝ) ^ (2 * b)) S ∧
        (CompleteBlk G B k ∨ AntiBlk G B k))
    (F₀ : Finset V) (hF₀ : F₀ ⊆ S) (hF₀c : ((4:ℝ)⁻¹ ^ 6) ^ t * S.card ≤ F₀.card)
    (hF₀s : MaxSparse G (4⁻¹ ^ 6) F₀) :
    ∃ y : ℝ, x ^ d ≤ y ∧ y ≤ x ∧ ∃ F ⊆ S, y ^ t * S.card ≤ F.card ∧ MaxSparse G y F := by
  set c : ℝ := 4⁻¹ ^ 6 with hc
  clear_value c
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c < 1 := by norm_num [hc]
  have hS0 : (0:ℝ) ≤ S.card := by positivity
  have hxd : x ^ d ≤ c := by
    have h1 : x ^ d ≤ (1/2) ^ d := pow_le_pow_left₀ hx.le hx2.le d
    have h2 : ((1:ℝ)/2) ^ d ≤ (1/2) ^ 12 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h3 : ((1:ℝ)/2) ^ 12 = c := by norm_num [hc]
    exact h1.trans (h2.trans h3.le)
  have key : ∀ n : ℕ, ∃ y : ℝ, x ^ d ≤ y ∧ y ≤ c ∧ (y ≤ x ∨ y ≤ c ^ (n + 1)) ∧
      ∃ F ⊆ S, y ^ t * S.card ≤ F.card ∧ MaxSparse G y F := by
    intro n
    induction n with
    | zero => exact ⟨c, hxd, le_rfl, Or.inr (by simp), F₀, hF₀, hF₀c, hF₀s⟩
    | succ n ih =>
      obtain ⟨y, hy1, hy2, hy3, F, hFS, hFc, hFs⟩ := ih
      by_cases hyx : y ≤ x
      · exact ⟨y, hy1, hy2, Or.inl hyx, F, hFS, hFc, hFs⟩
      push_neg at hyx
      have hy0 : 0 < y := hx.trans hyx
      have hy1' : y ≤ 1 := hy2.trans hc1.le
      have hy3' : y ≤ c ^ (n + 1) := hy3.resolve_left (not_le.mpr hyx)
      rcases h72 hy0 hy2 F (hS.mono hFS) hFs with ⟨T, hTF, hTc, hTs⟩ | ⟨k, hk, B, hB, hBc⟩
      · have hyd : y ^ d ≤ y * y := by
          rw [← pow_two]; exact pow_le_pow_of_le_one hy0.le hy1' (by omega)
        refine ⟨y ^ d, pow_le_pow_left₀ hx.le hyx.le d, ?_, Or.inr ?_, T, hTF.trans hFS, ?_, hTs⟩
        · exact (pow_le_of_le_one hy0.le hy1' (by omega)).trans hy2
        · calc y ^ d ≤ y * y := hyd
            _ ≤ c ^ (n + 1) * c := mul_le_mul hy3' hy2 hy0.le (by positivity)
            _ = c ^ (n + 1 + 1) := by ring
        · have e1 : (y ^ d) ^ t ≤ y ^ (16 * d ^ 3) * y ^ t := by
            rw [← pow_mul, ← pow_add]
            apply pow_le_pow_of_le_one hy0.le hy1'
            have : 16 * d ^ 3 ≤ d * t - t := by
              have h1 : d * t - t = (d - 1) * t := by rw [Nat.sub_mul, one_mul]
              rw [h1]
              calc 16 * d ^ 3 ≤ (d - 1) * (36 * d ^ 2) := by
                    have : 16 * d ^ 3 + 36 * d ^ 2 ≤ d * (36 * d ^ 2) := by nlinarith
                    rw [Nat.sub_mul, one_mul]; omega
                _ ≤ (d - 1) * t := Nat.mul_le_mul_left _ ht
            have : t ≤ d * t := Nat.le_mul_of_pos_left t (by omega)
            omega
          calc (y ^ d) ^ t * S.card ≤ y ^ (16 * d ^ 3) * y ^ t * S.card :=
                mul_le_mul_of_nonneg_right e1 hS0
            _ = y ^ (16 * d ^ 3) * (y ^ t * S.card) := by ring
            _ ≤ y ^ (16 * d ^ 3) * F.card := mul_le_mul_of_nonneg_left hFc (by positivity)
            _ ≤ T.card := hTc
      · exfalso
        apply hno
        set r := √(1 / y) with hr
        have hr2 : r * r = 1 / y := Real.mul_self_sqrt (by positivity)
        have hr64 : 2 ≤ r := by
          rw [hr, Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ hy0]
          have : y ≤ 4⁻¹ ^ 6 := hc ▸ hy2
          nlinarith
        set k' := ⌈r⌉₊ with hk'
        have hk'k : k' ≤ k := Nat.ceil_le.mpr hk
        have hrk : r ≤ k' := Nat.le_ceil r
        have hk'r : (k' : ℝ) < r + 1 := Nat.ceil_lt_add_one (by linarith)
        refine ⟨k', ?_, ?_, B, ?_, ?_⟩
        · have : (2:ℝ) ≤ k' := hr64.trans hrk
          exact_mod_cast this
        · calc (k' : ℝ) ≤ r * r := by nlinarith
            _ = 1 / y := hr2
            _ ≤ 1 / x := one_div_le_one_div_of_le hx hyx.le
        · refine (hB.trunc hk'k).mono hFS ?_
          have hk2 : 1 / y ≤ (k' : ℝ) ^ 2 := by rw [← hr2]; nlinarith
          have hyb : 1 ≤ y ^ b * (k' : ℝ) ^ (2 * b) := by
            have h1 : (1 / y) ^ b ≤ ((k' : ℝ) ^ 2) ^ b := pow_le_pow_left₀ (by positivity) hk2 b
            have h2 : y ^ b * (1 / y) ^ b = 1 := by
              rw [← mul_pow, mul_one_div_cancel hy0.ne', one_pow]
            rw [pow_mul]
            calc (1:ℝ) = y ^ b * (1 / y) ^ b := h2.symm
              _ ≤ y ^ b * ((k' : ℝ) ^ 2) ^ b := mul_le_mul_of_nonneg_left h1 (by positivity)
          have hk0 : (0:ℝ) < (k' : ℝ) ^ (2 * b) := by
            have : (0:ℝ) < k' := by linarith
            positivity
          rw [div_le_iff₀ hk0]
          have e : y ^ b ≤ y ^ (18 * d ^ 3) * y ^ t := by
            rw [← pow_add]; exact pow_le_pow_of_le_one hy0.le hy1' hb
          have e2 : y ^ b * S.card ≤ y ^ (18 * d ^ 3) * F.card := by
            calc y ^ b * S.card ≤ y ^ (18 * d ^ 3) * y ^ t * S.card :=
                  mul_le_mul_of_nonneg_right e hS0
              _ = y ^ (18 * d ^ 3) * (y ^ t * S.card) := by ring
              _ ≤ y ^ (18 * d ^ 3) * F.card := mul_le_mul_of_nonneg_left hFc (by positivity)
          calc (S.card : ℝ) ≤ y ^ b * (k' : ℝ) ^ (2 * b) * S.card := by nlinarith
            _ = y ^ b * S.card * (k' : ℝ) ^ (2 * b) := by ring
            _ ≤ y ^ (18 * d ^ 3) * F.card * (k' : ℝ) ^ (2 * b) :=
                mul_le_mul_of_nonneg_right e2 hk0.le
        · rcases hBc with h | h
          · exact Or.inl fun i hi j hj => h i (by omega) j (by omega)
          · exact Or.inr fun i hi j hj => h i (by omega) j (by omega)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx hc1
  obtain ⟨y, hy1, hy2, hy3, F, hFS, hFc, hFs⟩ := key n
  refine ⟨y, hy1, ?_, F, hFS, hFc, hFs⟩
  rcases hy3 with h | h
  · exact h
  · have : c ^ (n + 1) ≤ c ^ n := pow_le_pow_of_le_one hc0.le hc1.le (by omega)
    linarith

/-- (7.3 = 3.5) Every house-free set has an `x`-restricted subset (max degree `≤ x|T|` in `G`
or in `Gᶜ`) of size `x^a|S|`, or a complete or anticomplete blockade of `2 ≤ k ≤ 1/x` blocks of
size `|S|/k^a`. -/
theorem lemma73 : ∃ a : ℕ, 1 ≤ a ∧ ∀ {x : ℝ}, 0 < x → x < 1 / 2 →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V),
      FreeOn house G S →
      (∃ T ⊆ S, x ^ a * S.card ≤ T.card ∧ Restricted G x T) ∨
      ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ 1 / x ∧ ∃ B, IsBlk B k (S.card / (k : ℝ) ^ a) S ∧
        (CompleteBlk G B k ∨ AntiBlk G B k) := by
  obtain ⟨d, hd40, h72⟩ := lemma72
  set c : ℝ := 4⁻¹ ^ 6 with hc
  clear_value c
  have hc0 : 0 < c := by rw [hc]; positivity
  have hc1 : c < 1 := by norm_num [hc]
  obtain ⟨δ, hδ, hR⟩ := rodl house c hc0 (by norm_num [hc])
  obtain ⟨t₀, ht₀⟩ := exists_pow_lt_of_lt_one hδ hc1
  set t := t₀ + 36 * d ^ 2 with ht
  have hct : c ^ t ≤ δ := (pow_le_pow_of_le_one hc0.le hc1.le (by omega)).trans ht₀.le
  set b := d * t + 12 * t + 18 * d ^ 3 + 6 with hb
  clear_value t b
  refine ⟨2 * b, by omega, ?_⟩
  intro x hx hx2 V _ _ G S hS
  have hS0 : (0:ℝ) ≤ S.card := by positivity
  by_cases hsmall : x ^ (2 * b) * S.card ≤ 1
  · left
    rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨∅, subset_refl _, by simp, Or.inl (by simp [MaxSparse])⟩
    · refine ⟨{v}, by simpa using hv, by simpa using hsmall, Or.inl ?_⟩
      intro w hw
      rw [mem_singleton] at hw
      subst hw
      simp [Finset.filter_singleton, hx.le]
  push_neg at hsmall
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hpow : (1/2:ℝ) ^ (2 * b) * 64 ≤ c ^ t := by
    have e1 : (1/2:ℝ) ^ (2 * b) ≤ (1/2) ^ (12 * t + 6) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have e2 : (1/2:ℝ) ^ (12 * t + 6) * 64 = c ^ t := by
      have h12 : (1/2:ℝ) ^ 12 = c := by norm_num [hc]
      rw [pow_add, pow_mul, h12]; ring
    nlinarith
  have hxa : x ^ (2 * b) ≤ (1/2) ^ (2 * b) := pow_le_pow_left₀ hx.le hx2.le _
  obtain ⟨S', hS'S, hS'c, hS'r⟩ := hR G S hS
  have hS'c' : c ^ t * S.card ≤ S'.card :=
    (mul_le_mul_of_nonneg_right hct hS0).trans hS'c
  have hbig : (64:ℝ) < S'.card := by
    calc (64:ℝ) < 64 * (x ^ (2 * b) * S.card) := by linarith
      _ ≤ 64 * ((1/2) ^ (2 * b) * S.card) := by gcongr
      _ = (1/2:ℝ) ^ (2 * b) * 64 * S.card := by ring
      _ ≤ c ^ t * S.card := mul_le_mul_of_nonneg_right hpow hS0
      _ ≤ S'.card := hS'c'
  rcases hS'r with hsp | hsp
  · obtain ⟨y, hy1, hy2, F, hFS, hFc, hFs⟩ := lemma73_descent (t := t) (b := b) hd40 (by omega) (by omega) G S hS
      hx hx2 (fun hy hy6 F hF hsp => h72 hy (hy6.trans hc.ge) G F hF hsp) h2 S' hS'S (by rw [← hc]; exact hS'c')
      (by rw [← hc]; exact hsp)
    apply h1
    refine ⟨F, hFS, ?_, Or.inl (hFs.sub subset_rfl ?_)⟩
    · have e1 : x ^ (2 * b) ≤ (x ^ d) ^ t := by
        rw [← pow_mul]; exact pow_le_pow_of_le_one hx.le (by linarith) (by omega)
      have e2 : (x ^ d) ^ t ≤ y ^ t := pow_le_pow_left₀ (by positivity) hy1 t
      calc x ^ (2 * b) * S.card ≤ y ^ t * S.card :=
            mul_le_mul_of_nonneg_right (e1.trans e2) hS0
        _ ≤ F.card := hFc
    · exact mul_le_mul_of_nonneg_right hy2 (by positivity)
  · have hP5 : FreeOn (pathGraph 5) Gᶜ S' := by
      have := (freeOn_compl (H := house) (G := G) (S := S)).mpr hS
      simpa [house] using this.mono hS'S
    have h2T : 2 ≤ S'.card := by
      have : (2:ℝ) ≤ S'.card := by linarith
      exact_mod_cast this
    have hsp32 : MaxSparse Gᶜ (1 / 32) S' := hsp.sub subset_rfl (by
      have : c ≤ 1 / 32 := by rw [hc]; norm_num
      exact mul_le_mul_of_nonneg_right this (by positivity))
    obtain ⟨A, hA, B, hB, hAB, hAc, hBc, hanti⟩ := lemma44 Gᶜ S' hP5 h2T hsp32
    have hw : (S.card : ℝ) / ((2:ℕ) : ℝ) ^ (2 * b) ≤ S'.card / 32 := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h22 : (1/2:ℝ) ^ (2 * b) * 2 ^ (2 * b) = 1 := by
        rw [← mul_pow]; norm_num
      have e : (S.card : ℝ) = (1/2:ℝ) ^ (2 * b) * S.card * 2 ^ (2 * b) := by
        linear_combination (-(S.card:ℝ)) * h22
      have : (1/2:ℝ) ^ (2 * b) * S.card * 32 ≤ S'.card := by
        have h0 : 0 ≤ (1/2:ℝ) ^ (2 * b) * S.card := mul_nonneg (pow_nonneg (by norm_num) _) hS0
        have := mul_le_mul_of_nonneg_right hpow hS0
        linarith
      calc (S.card : ℝ) * 32 = (1/2:ℝ) ^ (2 * b) * S.card * 32 * 2 ^ (2 * b) := by
            nth_rewrite 1 [e]; ring
        _ ≤ S'.card * 2 ^ (2 * b) := mul_le_mul_of_nonneg_right this (by positivity)
    obtain ⟨hBlk, -⟩ := pureBlk_two_of_anticomplete_compl G S A B (hA.trans hS'S)
      (hB.trans hS'S) hAB hanti (hw.trans hAc) (hw.trans hBc)
    refine h2 ⟨2, le_rfl, ?_, _, hBlk, Or.inl (completeBlk_two_of_anticomplete_compl G A B hAB hanti)⟩
    push_cast
    rw [le_div_iff₀ hx]; linarith

/-- A family `𝒜` of disjoint, pairwise anticomplete sets inside `A`, each of size `≥ w`: a stable
set of leaves of a cotree (with `Gᶜ`, a clique of leaves). To collect blocks that together form a
sparse set. -/
def StabFam (G : SimpleGraph V) (A : Finset V) (w : ℝ) (𝒜 : Finset (Finset V)) : Prop :=
  (∀ X ∈ 𝒜, X ⊆ A ∧ w ≤ X.card) ∧
    ∀ X ∈ 𝒜, ∀ Y ∈ 𝒜, X ≠ Y → Disjoint X Y ∧ Anticomplete G X Y

/-- The cotree invariant of 7.4 for a set `A`: a stable family `𝒜` and a clique family `𝒞`
(each of blocks of size `≥ w` inside `A`) with `|A|^r ≤ #𝒜 · #𝒞 · M`. It is the fact
`α · ω ≥ #leaves` of a cotree, weighted by `|leaf|^r ≤ M`. -/
def CoInv (G : SimpleGraph V) (w M r : ℝ) (A : Finset V) : Prop :=
  ∃ 𝒜 𝒞 : Finset (Finset V), StabFam G A w 𝒜 ∧ StabFam Gᶜ A w 𝒞 ∧
    (A.card : ℝ) ^ r ≤ 𝒜.card * 𝒞.card * M

/-- The cotree invariant is symmetric under complementation (swap the two families). -/
theorem CoInv.compl {G : SimpleGraph V} {w M r : ℝ} {A : Finset V} (h : CoInv G w M r A) :
    CoInv Gᶜ w M r A := by
  obtain ⟨𝒜, 𝒞, h1, h2, h3⟩ := h
  refine ⟨𝒞, 𝒜, h2, by rwa [compl_compl], ?_⟩
  rw [mul_comm (𝒞.card : ℝ)]; exact h3

/-- A leaf: a set `A` with `w ≤ |A|` and `|A|^r ≤ M` satisfies the cotree invariant with both
families `{A}`. -/
theorem coInv_leaf (G : SimpleGraph V) {w M r : ℝ} {A : Finset V} (hw : w ≤ A.card)
    (hM : (A.card : ℝ) ^ r ≤ M) : CoInv G w M r A := by
  have hS : ∀ H : SimpleGraph V, StabFam H A w {A} := fun H =>
    ⟨fun X hX => by rw [mem_singleton.mp hX]; exact ⟨subset_rfl, hw⟩,
      fun X hX Y hY h => absurd ((mem_singleton.mp hX).trans (mem_singleton.mp hY).symm) h⟩
  exact ⟨{A}, {A}, hS G, hS Gᶜ, by simpa using hM⟩

/-- The union step of a cotree: if `A` contains an anticomplete blockade `B 0, …, B (k-1)` whose
blocks satisfy the cotree invariant and `|A|^r ≤ Σ |B i|^r`, then `A` satisfies it (stable
families add up, the largest clique family is kept). -/
theorem coInv_split (G : SimpleGraph V) {w M r : ℝ} (hw : 0 < w) (hM : 0 ≤ M) (A : Finset V)
    (B : ℕ → Finset V) (k : ℕ) (hk : 1 ≤ k) (hsub : ∀ i < k, B i ⊆ A)
    (hdisj : ∀ i < k, ∀ j < k, i ≠ j → Disjoint (B i) (B j)) (hanti : AntiBlk G B k)
    (hinv : ∀ i < k, CoInv G w M r (B i))
    (hsum : (A.card : ℝ) ^ r ≤ ∑ i ∈ range k, ((B i).card : ℝ) ^ r) : CoInv G w M r A := by
  have h' : ∀ i, ∃ 𝒜 𝒞 : Finset (Finset V), i < k → StabFam G (B i) w 𝒜 ∧
      StabFam Gᶜ (B i) w 𝒞 ∧ ((B i).card : ℝ) ^ r ≤ 𝒜.card * 𝒞.card * M := by
    intro i
    by_cases hi : i < k
    · obtain ⟨𝒜, 𝒞, h⟩ := hinv i hi; exact ⟨𝒜, 𝒞, fun _ => h⟩
    · exact ⟨∅, ∅, fun h => absurd h hi⟩
  choose 𝒜 𝒞 h𝒜 using h'
  obtain ⟨i₀, hi₀, hmax⟩ := exists_max_image (range k) (fun i => (𝒞 i).card)
    ⟨0, mem_range.mpr (by omega)⟩
  rw [mem_range] at hi₀
  refine ⟨(range k).biUnion 𝒜, 𝒞 i₀, ⟨fun X hX => ?_, fun X hX Y hY hXY => ?_⟩, ?_, ?_⟩
  · rw [mem_biUnion] at hX
    obtain ⟨i, hi, hXi⟩ := hX
    rw [mem_range] at hi
    have h1 := (h𝒜 i hi).1.1 X hXi
    exact ⟨h1.1.trans (hsub i hi), h1.2⟩
  · rw [mem_biUnion] at hX hY
    obtain ⟨i, hi, hXi⟩ := hX
    obtain ⟨j, hj, hYj⟩ := hY
    rw [mem_range] at hi hj
    by_cases hij : i = j
    · subst hij; exact (h𝒜 i hi).1.2 X hXi Y hYj hXY
    · have hX' := ((h𝒜 i hi).1.1 X hXi).1
      have hY' := ((h𝒜 j hj).1.1 Y hYj).1
      exact ⟨(hdisj i hi j hj hij).mono hX' hY',
        fun a ha b hb => hanti i hi j hj hij a (hX' ha) b (hY' hb)⟩
  · obtain ⟨h1, h2⟩ := (h𝒜 i₀ hi₀).2.1
    exact ⟨fun X hX => ⟨(h1 X hX).1.trans (hsub i₀ hi₀), (h1 X hX).2⟩, h2⟩
  · have hcard : ((range k).biUnion 𝒜).card = ∑ i ∈ range k, (𝒜 i).card := by
      rw [card_biUnion]
      intro i hi j hj hij
      rw [mem_coe, mem_range] at hi hj
      rw [Function.onFun, Finset.disjoint_left]
      intro X hXi hXj
      have hX1 := (h𝒜 i hi).1.1 X hXi
      have hX2 := (h𝒜 j hj).1.1 X hXj
      have hX0 : X = ∅ :=
        (Finset.disjoint_self_iff_empty X).mp ((hdisj i hi j hj hij).mono hX1.1 hX2.1)
      have := hX1.2
      rw [hX0] at this
      simp at this
      linarith
    calc (A.card : ℝ) ^ r ≤ ∑ i ∈ range k, ((B i).card : ℝ) ^ r := hsum
      _ ≤ ∑ i ∈ range k, ((𝒜 i).card : ℝ) * (𝒞 i₀).card * M := by
          apply sum_le_sum
          intro i hi
          rw [mem_range] at hi
          refine ((h𝒜 i hi).2.2).trans ?_
          have : ((𝒞 i).card : ℝ) ≤ (𝒞 i₀).card := by exact_mod_cast hmax i (mem_range.mpr hi)
          gcongr
      _ = ((range k).biUnion 𝒜).card * (𝒞 i₀).card * M := by
          rw [← sum_mul, ← sum_mul, hcard]; push_cast; ring

/-- From a stable family of `≥ 1/ε` blocks of size `≥ w` inside `S`: a set `T ⊆ S` with
`|T| ≥ w` in which every vertex has `≤ ε|T|` neighbours (take `⌈w⌉` vertices from each block; a
vertex sees only its own block). To finish 7.4 from a large stable or clique set of leaves. -/
theorem maxSparse_of_stabFam (G : SimpleGraph V) {S : Finset V} {w ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {𝒜 : Finset (Finset V)} (h : StabFam G S w 𝒜) (hq : 1 / ε ≤ 𝒜.card) :
    ∃ T ⊆ S, w ≤ T.card ∧ MaxSparse G ε T := by
  set s := ⌈w⌉₊ with hs
  have h' : ∀ X, ∃ Y : Finset V, X ∈ 𝒜 → Y ⊆ X ∧ Y.card = s := by
    intro X
    by_cases hX : X ∈ 𝒜
    · obtain ⟨Y, hY, hYc⟩ := exists_subset_card_eq (Nat.ceil_le.mpr (h.1 X hX).2)
      exact ⟨Y, fun _ => ⟨hY, hYc⟩⟩
    · exact ⟨∅, fun h => absurd h hX⟩
  choose f hf using h'
  have hcard : (𝒜.biUnion f).card = 𝒜.card * s := by
    rw [card_biUnion]
    · rw [sum_congr rfl (fun X hX => (hf X hX).2)]; simp
    · intro X hX Y hY hXY
      exact ((h.2 X (mem_coe.mp hX) Y (mem_coe.mp hY) hXY).1).mono (hf X (mem_coe.mp hX)).1
        (hf Y (mem_coe.mp hY)).1
  have hq1 : 1 ≤ ε * 𝒜.card := by rw [div_le_iff₀ hε] at hq; linarith
  have hq0 : (1:ℝ) ≤ 𝒜.card := by nlinarith
  refine ⟨𝒜.biUnion f, fun v hv => ?_, ?_, fun v hv => ?_⟩
  · rw [mem_biUnion] at hv
    obtain ⟨X, hX, hvX⟩ := hv
    exact (h.1 X hX).1 ((hf X hX).1 hvX)
  · rw [hcard]; push_cast
    have : w ≤ (s : ℝ) := Nat.le_ceil w
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  · rw [mem_biUnion] at hv
    obtain ⟨X, hX, hvX⟩ := hv
    have hsub : (𝒜.biUnion f).filter (G.Adj v) ⊆ f X := by
      intro u hu
      rw [mem_filter, mem_biUnion] at hu
      obtain ⟨⟨Y, hY, huY⟩, hadj⟩ := hu
      by_cases hXY : X = Y
      · subst hXY; exact huY
      · exact absurd hadj ((h.2 X hX Y hY hXY).2 v ((hf X hX).1 hvX) u ((hf Y hY).1 huY))
    have h1 : (((𝒜.biUnion f).filter (G.Adj v)).card : ℝ) ≤ s := by
      rw [← (hf X hX).2]; exact_mod_cast card_le_card hsub
    rw [hcard]; push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) s]

/-- (7.4) Splits into complete or anticomplete blockades everywhere give a restricted set. -/
theorem thm74 (G : SimpleGraph V) (S : Finset V) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (a : ℕ) (ha : 1 ≤ a)
    (hyp : ∀ F ⊆ S, ε ^ (2 * a) * S.card ≤ F.card →
      ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ 1 / ε ∧ ∃ B, IsBlk B k (F.card / (k : ℝ) ^ a) F ∧
        (CompleteBlk G B k ∨ AntiBlk G B k)) :
    ∃ T ⊆ S, ε ^ (3 * a) * S.card ≤ T.card ∧ Restricted G ε T := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨∅, subset_refl _, by simp, Or.inl (by simp [MaxSparse])⟩
  have hS0 : (0:ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hε1 : ε ≤ 1 := by linarith
  have ha0 : a ≠ 0 := by omega
  set w := ε ^ (3 * a) * (S.card : ℝ) with hw
  set r : ℝ := (a:ℝ)⁻¹ with hr
  set M := ε ^ 2 * (S.card : ℝ) ^ r with hM
  have hw0 : 0 < w := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hM0 : 0 ≤ M := by positivity
  have key : ∀ n : ℕ, ∀ A ⊆ S, A.card ≤ n → w ≤ A.card → CoInv G w M r A := by
    intro n
    induction n with
    | zero =>
      intro A _ hn hwA
      have : A.card = 0 := by omega
      rw [this] at hwA; simp at hwA; linarith
    | succ n ih =>
      intro A hAS hn hwA
      by_cases hleaf : (A.card : ℝ) < ε ^ (2 * a) * S.card
      · apply coInv_leaf G hwA
        calc (A.card : ℝ) ^ r ≤ (ε ^ (2 * a) * S.card) ^ r :=
              Real.rpow_le_rpow (by positivity) hleaf.le hr0
          _ = M := by
              rw [Real.mul_rpow (by positivity) (by positivity), pow_mul,
                Real.pow_rpow_inv_natCast (by positivity) ha0]
      push_neg at hleaf
      obtain ⟨k, hk2, hkε, B, hB, hBc⟩ := hyp A hAS hleaf
      have hk0 : (0:ℝ) < k := by
        have : (2:ℝ) ≤ k := by exact_mod_cast hk2
        linarith
      have hBw : ∀ i < k, w ≤ (B i).card := by
        intro i hi
        refine le_trans ?_ (hB.card i hi)
        rw [le_div_iff₀ (by positivity)]
        have hek : ε * k ≤ 1 := by rw [le_div_iff₀ hε] at hkε; linarith
        calc w * (k : ℝ) ^ a = ε ^ (2 * a) * S.card * (ε * k) ^ a := by rw [hw]; ring
          _ ≤ ε ^ (2 * a) * S.card * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hek) (by positivity)
          _ ≤ A.card := by rw [mul_one]; exact hleaf
      have hlt : ∀ i < k, (B i).card ≤ n := by
        intro i hi
        obtain ⟨j, hj, hij⟩ : ∃ j < k, i ≠ j :=
          if h : i = 0 then ⟨1, by omega, by omega⟩ else ⟨0, by omega, h⟩
        have hd := hB.disj i hi j hj hij
        have h1 : (B i).card + (B j).card ≤ A.card := by
          rw [← card_union_of_disjoint hd]
          exact card_le_card (union_subset (hB.sub i hi) (hB.sub j hj))
        have h2 : 1 ≤ (B j).card := by
          have : (0:ℝ) < (B j).card := hw0.trans_le (hBw j hj)
          exact_mod_cast this
        omega
      have hinv : ∀ i < k, CoInv G w M r (B i) := fun i hi =>
        ih (B i) ((hB.sub i hi).trans hAS) (hlt i hi) (hBw i hi)
      have hsum : (A.card : ℝ) ^ r ≤ ∑ i ∈ range k, ((B i).card : ℝ) ^ r := by
        have hterm : ∀ i ∈ range k, (A.card : ℝ) ^ r / k ≤ ((B i).card : ℝ) ^ r := by
          intro i hi
          have := Real.rpow_le_rpow (by positivity) (hB.card i (mem_range.mp hi)) hr0
          rwa [Real.div_rpow (by positivity) (by positivity),
            Real.pow_rpow_inv_natCast hk0.le ha0] at this
        have := card_nsmul_le_sum (range k) _ _ hterm
        rw [card_range, nsmul_eq_mul, mul_div_cancel₀ _ hk0.ne'] at this
        exact this
      rcases hBc with hc | han
      · have han' : AntiBlk Gᶜ B k := fun i hi j hj hij a ha b hb hab =>
          ((compl_adj G a b).mp hab).2 (hc i hi j hj hij a ha b hb)
        have := coInv_split Gᶜ hw0 hM0 A B k (by omega) hB.sub hB.disj han'
          (fun i hi => (hinv i hi).compl) hsum
        simpa using this.compl
      · exact coInv_split G hw0 hM0 A B k (by omega) hB.sub hB.disj han hinv hsum
  have hwS : w ≤ S.card := by
    rw [hw]
    calc ε ^ (3 * a) * S.card ≤ 1 * S.card :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ hε.le hε1) hS0.le
      _ = S.card := one_mul _
  obtain ⟨𝒜, 𝒞, h𝒜, h𝒞, hineq⟩ := key S.card S subset_rfl le_rfl hwS
  have hSr : 0 < (S.card : ℝ) ^ r := Real.rpow_pos_of_pos hS0 r
  have h1 : 1 ≤ (𝒜.card : ℝ) * 𝒞.card * ε ^ 2 := by
    rw [hM] at hineq
    have : 1 * (S.card : ℝ) ^ r ≤ ((𝒜.card : ℝ) * 𝒞.card * ε ^ 2) * (S.card : ℝ) ^ r := by
      rw [one_mul]; linarith [hineq, show (𝒜.card : ℝ) * 𝒞.card * (ε ^ 2 * (S.card : ℝ) ^ r)
        = ((𝒜.card : ℝ) * 𝒞.card * ε ^ 2) * (S.card : ℝ) ^ r by ring]
    exact le_of_mul_le_mul_right this hSr
  by_cases hp : 1 / ε ≤ 𝒜.card
  · obtain ⟨T, hT, hTc, hTs⟩ := maxSparse_of_stabFam G hε hε1 h𝒜 hp
    exact ⟨T, hT, hTc, Or.inl hTs⟩
  by_cases hq : 1 / ε ≤ 𝒞.card
  · obtain ⟨T, hT, hTc, hTs⟩ := maxSparse_of_stabFam Gᶜ hε hε1 h𝒞 hq
    exact ⟨T, hT, hTc, Or.inr hTs⟩
  exfalso
  push_neg at hp hq
  rw [lt_div_iff₀ hε] at hp hq
  have hp0 : (0:ℝ) ≤ 𝒜.card * ε := by positivity
  have hq0 : (0:ℝ) ≤ 𝒞.card * ε := by positivity
  have : ((𝒜.card : ℝ) * ε) * (𝒞.card * ε) < 1 := by nlinarith
  nlinarith

/-- A set of size `≥ y²` in which every vertex has at most `|T| / y²` neighbours (`y ≥ 2`)
has an independent subset of size `≥ y` (greedy, memo `exists_indep_greedy`). To get a
homogeneous set of polynomial size from a polynomial-size max-degree-sparse set. -/
theorem exists_indep_of_maxSparse (G : SimpleGraph V) {y : ℝ} (hy : 2 ≤ y) {T : Finset V}
    (hT : MaxSparse G (1 / y ^ 2) T) (hTc : y ^ 2 ≤ T.card) :
    ∃ I ⊆ T, G.IsIndepSet (I : Set V) ∧ y ≤ (I.card : ℝ) := by
  set D := ⌊1 / y ^ 2 * T.card⌋₊ with hD
  obtain ⟨I, hIT, hI, hIc⟩ := exists_indep_greedy G D T fun v hv =>
    Nat.le_floor (hT v hv)
  refine ⟨I, hIT, hI, ?_⟩
  have hD' : (D : ℝ) ≤ 1 / y ^ 2 * T.card := Nat.floor_le (by positivity)
  have h1 : (T.card : ℝ) ≤ (1 / y ^ 2 * T.card + 1) * I.card := by
    have : (T.card : ℝ) ≤ (D + 1) * I.card := by exact_mod_cast hIc
    nlinarith [Nat.cast_nonneg (α := ℝ) I.card]
  have hy0 : 0 < y ^ 2 := by positivity
  have h2 : (T.card : ℝ) * y ^ 2 ≤ (T.card + y ^ 2) * I.card := by
    have := mul_le_mul_of_nonneg_right h1 hy0.le
    have e : (1 / y ^ 2 * T.card + 1) * I.card * y ^ 2 = (T.card + y ^ 2) * I.card := by
      field_simp
    linarith
  by_contra hlt
  push Not at hlt
  have h3 : (T.card : ℝ) * y ^ 2 < (T.card + y ^ 2) * y :=
    h2.trans_lt (mul_lt_mul_of_pos_left hlt (by positivity))
  have h4 : y ^ 2 * (y ^ 2 - y) ≤ (T.card : ℝ) * (y ^ 2 - y) :=
    mul_le_mul_of_nonneg_right hTc (by nlinarith)
  have h5 : 2 * y ^ 3 ≤ y * y ^ 3 := mul_le_mul_of_nonneg_right hy (by positivity)
  nlinarith

/-- (1.5) `P5` has the polynomial Rödl property: every induced-`P5`-free set `S` has a subset of
size `ε^(3a)|S|` in which every vertex has `≤ ε|T|` neighbours in `G` or in `Gᶜ` (polynomial
Rödl, Nguyen–Scott–Seymour 2023). Gives the Erdős–Hajnal property for `P5`. -/
theorem thm15 : ∃ a : ℕ, 1 ≤ a ∧ ∀ {ε : ℝ}, 0 < ε → ε < 1 / 2 →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V),
      FreeOn (pathGraph 5) G S → ∃ T ⊆ S, ε ^ (3 * a) * S.card ≤ T.card ∧ Restricted G ε T := by
  obtain ⟨a, ha, h73⟩ := lemma73
  refine ⟨a, ha, ?_⟩
  intro ε hε hε2 V _ _ G S hS
  have hS' : FreeOn house Gᶜ S := (freeOn_compl (H := pathGraph 5) (G := G) (S := S)).mpr hS
  have hR : ∀ T : Finset V, Restricted Gᶜ ε T → Restricted G ε T := fun T h =>
    h.symm.imp_left (by simp)
  by_cases hex : ∃ T ⊆ S, ε ^ (3 * a) * S.card ≤ T.card ∧ Restricted Gᶜ ε T
  · obtain ⟨T, hT, hTc, hTr⟩ := hex
    exact ⟨T, hT, hTc, hR T hTr⟩
  exfalso
  apply hex
  apply thm74 Gᶜ S hε hε2 a ha
  intro F hFS hF
  rcases h73 hε hε2 Gᶜ F (hS'.mono hFS) with ⟨T, hTF, hTc, hTr⟩ | h
  · exfalso
    apply hex
    refine ⟨T, hTF.trans hFS, ?_, hTr⟩
    calc ε ^ (3 * a) * S.card = ε ^ a * (ε ^ (2 * a) * S.card) := by ring
      _ ≤ ε ^ a * F.card := mul_le_mul_of_nonneg_left hF (by positivity)
      _ ≤ T.card := hTc
  · exact h

end Erdos61P5.Path5
