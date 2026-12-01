import OMAStatements.S_mo_472264
import Mathlib

open Module

universe u v

private theorem t (h : type_of% @OMA.S_mo_472264.main.{u, v}) : False := by
  suffices ∀ (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L], finrank K L = 2 → False from
    let _ : Algebra (ULift.{u} ℝ) (ULift.{v} ℂ) := (RingHom.ulift (algebraMap ℝ ℂ)).toAlgebra
    this _ _ (by rw [← Complex.finrank_real_complex]; exact Algebra.finrank_eq_of_equiv_equiv ULift.ringEquiv ULift.ringEquiv rfl)
  intro K L _ _ _ hr
  let _ : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  let _ := IntermediateField.isSimpleOrder_of_finrank_prime K L (hr ▸ Nat.prime_two)
  have hp : 0 < finrank K (⊤ : Submodule K L) := by simp [hr]
  have := (@h K L _ _ _ ⊤ ⊤ (Module.finite_of_finrank_pos hp) (Module.finite_of_finrank_pos hp) hp hp
    fun a b M h1 h2 _ => (h2 ((eq_bot_or_eq_top M).resolve_left h1)).elim).trans (Submodule.finrank_le _)
  simp [hr] at this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472264.main) := t
