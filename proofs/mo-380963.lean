import OMAStatements.S_mo_380963
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_380963.main := by
  intro F L _ _ _ _ pb hd x
  have : FiniteDimensional F L := .of_basis pb.basis
  let ℓ := pb.basis.coord ⟨pb.dim - 1, by omega⟩
  have := LinearMap.finrank_range_add_finrank_ker ℓ
  have : Module.finrank F (LinearMap.range ℓ) ≤ 1 := by simpa using (LinearMap.range ℓ).finrank_le
  have := pb.finrank
  obtain ⟨s, hs, hs0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt
    (f := (ℓ ∘ₗ LinearMap.mulLeft F x).domRestrict (LinearMap.ker ℓ)) (by rw [Module.finrank_self]; omega))
  refine ⟨x * s, s, fun h => hs0 (Subtype.ext h), fun ⟨_, _⟩ hi => ?_, fun ⟨_, _⟩ hi => ?_, rfl⟩ <;> subst hi
  · simpa [ℓ] using hs
  · exact s.2
