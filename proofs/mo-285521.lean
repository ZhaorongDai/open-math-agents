import OMAStatements.S_mo_285521

/-! Proof. Send `x : V → A` to its fibres `s ↦ {v | x v = s}`; exactly one fibre contains each
vertex, namely the one for `x v`. The inverse picks, at each vertex, the unique symbol whose
predicate holds. Then `v ∈ (e x) s ↔ x v = s` by definition, and since `σ '' S = σ.symm ⁻¹' S`, the
fibres of `y` are the `σ`-images of the fibres of `x` exactly when `y = x ∘ σ.symm`. -/

theorem OMA.solution : type_of% @OMA.S_mo_285521.main := by
  intro V A
  refine ⟨⟨fun x => ⟨fun s => {v | x v = s}, fun v => ⟨x v, rfl, fun _ => Eq.symm⟩⟩, fun P v => (P.2 v).choose,
    fun x => ?_, fun P => Subtype.ext ?_⟩, fun _ _ _ => Iff.rfl, fun σ x y =>
    ⟨fun h => funext fun v => (h _).ge ⟨σ.symm v, rfl, σ.apply_symm_apply v⟩,
      by rintro rfl s; exact (σ.image_eq_preimage_symm {v | x v = s}).symm⟩⟩
  · funext v
    exact (Exists.choose_spec (⟨x v, rfl, fun _ => Eq.symm⟩ : ∃! s, x v = s)).1.symm
  · ext s v
    show (P.2 v).choose = s ↔ _
    exact ⟨by rintro rfl; exact (P.2 v).choose_spec.1, fun h => ((P.2 v).choose_spec.2 s h).symm⟩
