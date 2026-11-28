import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57795

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.or, [3, 6]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [1, 11]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [2, 13]⟩,
    ⟨.and, [0, 10]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem witnessFit : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_57795

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_meta_57795 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (49850 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  exact ⟨PEqualNP.Outside.L_meta_57795.witness, PEqualNP.Outside.L_meta_57795.witnessFit, by decide, by decide +kernel⟩
