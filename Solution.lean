module

public import Erdos61P5

public section

open SimpleGraph Finset Real Filter
open scoped Classical

namespace Erdos61P5

open Erdos61P5 Erdos61P5.Path5

variable {V : Type} [Fintype V] [DecidableEq V]

/-- (1.2) Erdős 61 for `P5`. -/
theorem p5 : ∃ c > (0 : ℝ), IsErdosHajnalLowerBound (pathGraph 5)
    (fun n : ℕ => (n : ℝ) ^ c) := by
  obtain ⟨a, ha, h15⟩ := thm15
  set c : ℝ := 1 / (6 * a + 2) with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  refine ⟨c, hc0, ?_⟩
  have hs : Tendsto (fun n : ℕ => (n : ℝ) ^ c) atTop atTop :=
    (tendsto_rpow_atTop hc0).comp tendsto_natCast_atTop_atTop
  filter_upwards [hs.eventually_ge_atTop 2] with n hn G hG
  set y := (n : ℝ) ^ c with hy
  have hy2 : (2:ℝ) ≤ y := hn
  have hy0 : 0 < y := by linarith
  have hn' : y ^ (6 * a + 2) = (n : ℝ) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have : c * ((6 * a + 2 : ℕ) : ℝ) = 1 := by
      rw [hc]; push_cast; field_simp
    rw [this, Real.rpow_one]
  have hF : FreeOn (pathGraph 5) G univ := fun ⟨g, _, hg⟩ => hG ⟨g, hg⟩
  have hε0 : 0 < 1 / y ^ 2 := by positivity
  have hε2 : 1 / y ^ 2 < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨T, -, hTc, hT⟩ := h15 hε0 hε2 G univ hF
  have hTc' : y ^ 2 ≤ T.card := by
    have : (1 / y ^ 2) ^ (3 * a) * ((univ : Finset (Fin n)).card : ℝ) = y ^ 2 := by
      rw [card_univ, Fintype.card_fin, ← hn', div_pow, one_pow, ← pow_mul]
      field_simp
      ring
    linarith
  rcases hT with hT | hT
  · left
    obtain ⟨I, -, hI, hIc⟩ := exists_indep_of_maxSparse G hy2 hT hTc'
    exact hIc.trans (by exact_mod_cast hI.card_le_indepNum)
  · right
    obtain ⟨I, -, hI, hIc⟩ := exists_indep_of_maxSparse Gᶜ hy2 hT hTc'
    rw [← indepNum_compl]
    exact hIc.trans (by exact_mod_cast hI.card_le_indepNum)

end Erdos61P5
