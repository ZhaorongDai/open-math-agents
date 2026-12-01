import OMAStatements.S_mo_320080
import Mathlib

open OMA.S_mo_320080 in
theorem OMA.solution : type_of% @OMA.S_mo_320080.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let e (i : Fin (m + 2)) : ℝ := if i = 0 then 1 else 0
  have q (x : Fin (m + 2) → ℝ) : quartic (fun i j k l => e i * e j * e k * e l) x = x 0 ^ 4 := by
    simp [quartic, e]; ring
  refine ⟨fun i j k l => e i * e j * e k * e l, 3, fun _ _ _ _ => ⟨by ring, by ring, by ring⟩, fun h => ?_,
    fun i j k l => ?_, fun x => q x ▸ by positivity, fun i => if i = 1 then 1 else 0, fun h => by simpa using congrFun h 1, by simp [q]⟩
  · simpa [e] using congrFun (congrFun (congrFun (congrFun h 0) 0) 0) 0
  · simp [e]; split_ifs <;> norm_num
