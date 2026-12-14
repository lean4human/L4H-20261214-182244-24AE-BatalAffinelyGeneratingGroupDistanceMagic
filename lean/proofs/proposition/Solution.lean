-- trureturing-ref: 2e51c23e4a38f3bd4de097f35feef5be655f4726
import Target
import D5.S3.Combinatorics.Graph.DistanceMagic.BatalGeneratingMagicRefutation

private theorem label_closure_eq_top_of_differences {V Γ : Type} [AddCommGroup Γ]
    (f : V → Γ)
    (hAffine : AddSubgroup.closure (Set.range (fun vw : V × V => f vw.1 - f vw.2)) = ⊤) :
    AddSubgroup.closure (Set.range f) = ⊤ := by
  have hLe :
      AddSubgroup.closure (Set.range (fun vw : V × V => f vw.1 - f vw.2)) ≤
        AddSubgroup.closure (Set.range f) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨⟨v, w⟩, rfl⟩
    exact (AddSubgroup.closure (Set.range f)).sub_mem
      (AddSubgroup.subset_closure ⟨v, rfl⟩) (AddSubgroup.subset_closure ⟨w, rfl⟩)
  rw [hAffine] at hLe
  exact le_antisymm le_top hLe

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hAffine
  unfold wishpool_target_prop at hAffine
  refine Trureturing.OpenProblems.BatalDistanceMagic.result ?_
  unfold Trureturing.OpenProblems.BatalDistanceMagic.claim
  intro V finiteV G decidableAdj hOrdinary Γ groupΓ finiteΓ hCard
  obtain ⟨f, hMagic, hDifferences⟩ :=
    hAffine V finiteV G decidableAdj hOrdinary Γ groupΓ finiteΓ hCard
  exact ⟨f, hMagic, @label_closure_eq_top_of_differences V Γ groupΓ f hDifferences⟩
