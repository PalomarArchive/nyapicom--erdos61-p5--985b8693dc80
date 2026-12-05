module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős–Hajnal lower bounds

The definition used by the advertised statement in `Challenge.lean`, repeated here so that the
proof development can use it. It agrees verbatim with the one in `Challenge.lean` (Comparator
checks this) and with `Erdos61.IsErdosHajnalLowerBound` of google-deepmind/formal-conjectures.
-/

@[expose] public section

open Filter SimpleGraph

namespace Erdos61P5

/-- `f` is an Erdős–Hajnal lower bound for `H`: for all large `n`, every graph on `Fin n` with
no induced copy of `H` has a clique or an independent set of size at least `f n`. -/
def IsErdosHajnalLowerBound {α : Type*} [Fintype α] [DecidableEq α]
  (H : SimpleGraph α) (f : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
    (¬∃ g : α ↪ Fin n, H = G.comap g) → G.indepNum ≥ f n ∨ G.cliqueNum ≥ f n

end Erdos61P5
