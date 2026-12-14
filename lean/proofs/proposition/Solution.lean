import Target

def nb24 : Fin 12 → Finset (Fin 12) :=
  ![{5, 8, 9},
    {3, 5, 6, 7},
    {5, 7, 10},
    {1, 5, 7, 8},
    {5, 6, 11},
    {0, 1, 2, 3, 4, 9},
    {1, 4, 7, 9},
    {1, 2, 3, 6, 8},
    {0, 3, 7, 11},
    {0, 5, 6, 10},
    {2, 9, 11},
    {4, 8, 10}]

def G24 : SimpleGraph (Fin 12) where
  Adj a b := b ∈ nb24 a
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance G24.decAdj : DecidableRel G24.Adj := fun a b =>
  inferInstanceAs (Decidable (b ∈ nb24 a))

def lab24 : Fin 12 ≃ {k : ℕ // 1 ≤ k ∧ k ≤ Fintype.card (Fin 12)} where
  toFun v := ⟨v.val + 1, by simp only [Fintype.card_fin]; omega⟩
  invFun k := ⟨k.val - 1, by have := k.2; simp only [Fintype.card_fin] at this; omega⟩
  left_inv v := by ext; simp
  right_inv k := by ext; simp only; have := k.2; omega

theorem G24.nbhd (v : Fin 12) : G24.neighborFinset v = nb24 v := by
  ext w
  rw [SimpleGraph.mem_neighborFinset]
  rfl

theorem G24.magic (v : Fin 12) :
    ∑ u ∈ G24.neighborFinset v, ((lab24 u).val : ℤ) = 25 := by
  rw [G24.nbhd]
  change ∑ u ∈ nb24 v, ((u.val + 1 : ℕ) : ℤ) = 25
  revert v
  decide

theorem char2_aux : ∀ d : ZMod 2 × ZMod 2, d + d = 0 ∧ -d = d := by decide

theorem final_aux : ∀ d : ZMod 2 × ZMod 2,
    ((1, 0) : ZMod 2 × ZMod 2) = 0 ∨ ((1, 0) : ZMod 2 × ZMod 2) = d →
    ((0, 1) : ZMod 2 × ZMod 2) = 0 ∨ ((0, 1) : ZMod 2 × ZMod 2) = d → False := by
  decide

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨f, ⟨γ, hf⟩, htop⟩ := h (Fin 12) inferInstance G24 inferInstance
    ⟨lab24, 25, G24.magic⟩ ((ZMod 2 × ZMod 2) × ZMod 3) inferInstance inferInstance
    (by rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin])
  have e : ∀ v, ∑ u ∈ nb24 v, (f u).1 = γ.1 := fun v => by
    rw [← G24.nbhd, ← Prod.fst_sum]
    exact congrArg Prod.fst (hf v)
  have e0 := e 0
  simp [nb24, Finset.sum_insert] at e0
  have e1 := e 1
  simp [nb24, Finset.sum_insert] at e1
  have e2 := e 2
  simp [nb24, Finset.sum_insert] at e2
  have e3 := e 3
  simp [nb24, Finset.sum_insert] at e3
  have e4 := e 4
  simp [nb24, Finset.sum_insert] at e4
  have e5 := e 5
  simp [nb24, Finset.sum_insert] at e5
  have e6 := e 6
  simp [nb24, Finset.sum_insert] at e6
  have e7 := e 7
  simp [nb24, Finset.sum_insert] at e7
  have e8 := e 8
  simp [nb24, Finset.sum_insert] at e8
  have e9 := e 9
  simp [nb24, Finset.sum_insert] at e9
  have e10 := e 10
  simp [nb24, Finset.sum_insert] at e10
  have e11 := e 11
  simp [nb24, Finset.sum_insert] at e11
  have h2 : (2 : ZMod 2 × ZMod 2) = 0 := by decide
  have k0 : (f 0).1 = γ.1 := by
    linear_combination e1 + e4 + e8 + ((-1) * (f 3).1 + (-1) * (f 5).1 + (-1) * (f 6).1 + (-1) * (f 7).1 + (-1) * (f 11).1 + (1) * γ.1) * h2
  have k1 : (f 1).1 = 0 := by
    linear_combination e0 + e2 + e6 + e11 + ((-1) * (f 4).1 + (-1) * (f 5).1 + (-1) * (f 7).1 + (-1) * (f 8).1 + (-1) * (f 9).1 + (-1) * (f 10).1 + (2) * γ.1) * h2
  have k2 : (f 2).1 = γ.1 := by
    linear_combination e1 + e3 + e7 + ((-1) * (f 1).1 + (-1) * (f 3).1 + (-1) * (f 5).1 + (-1) * (f 6).1 + (-1) * (f 7).1 + (-1) * (f 8).1 + (1) * γ.1) * h2
  have k3 : (f 3).1 = 0 := by
    linear_combination e2 + e4 + e6 + e7 + e10 + e11 + ((-1) * (f 1).1 + (-1) * (f 2).1 + (-1) * (f 4).1 + (-1) * (f 5).1 + (-1) * (f 6).1 + (-1) * (f 7).1 + (-1) * (f 8).1 + (-1) * (f 9).1 + (-1) * (f 10).1 + (-1) * (f 11).1 + (3) * γ.1) * h2
  have k4 : (f 4).1 = γ.1 := by
    linear_combination e0 + e3 + e6 + ((-1) * (f 1).1 + (-1) * (f 5).1 + (-1) * (f 7).1 + (-1) * (f 8).1 + (-1) * (f 9).1 + (1) * γ.1) * h2
  have k5 : (f 5).1 = 0 := by
    linear_combination e6 + e7 + e8 + e9 + e10 + e11 + ((-1) * (f 0).1 + (-1) * (f 1).1 + (-1) * (f 2).1 + (-1) * (f 3).1 + (-1) * (f 4).1 + (-1) * (f 6).1 + (-1) * (f 7).1 + (-1) * (f 8).1 + (-1) * (f 9).1 + (-1) * (f 10).1 + (-1) * (f 11).1 + (3) * γ.1) * h2
  have k6 : (f 6).1 = γ.1 := by
    linear_combination e1 + e3 + e4 + e5 + e9 + e10 + e11 + ((-1) * (f 0).1 + (-1) * (f 1).1 + (-1) * (f 2).1 + (-1) * (f 3).1 + (-1) * (f 4).1 + (-2) * (f 5).1 + (-1) * (f 6).1 + (-1) * (f 7).1 + (-1) * (f 8).1 + (-1) * (f 9).1 + (-1) * (f 10).1 + (-1) * (f 11).1 + (3) * γ.1) * h2
  have k7 : (f 7).1 = 0 := by
    linear_combination e2 + e3 + e5 + e8 + e10 + e11 + ((-1) * (f 0).1 + (-1) * (f 1).1 + (-1) * (f 2).1 + (-1) * (f 3).1 + (-1) * (f 4).1 + (-1) * (f 5).1 + (-1) * (f 7).1 + (-1) * (f 8).1 + (-1) * (f 9).1 + (-1) * (f 10).1 + (-1) * (f 11).1 + (3) * γ.1) * h2
  have k8 : (f 8).1 = γ.1 := by
    linear_combination e0 + e5 + e7 + e9 + e11 + ((-1) * (f 0).1 + (-1) * (f 1).1 + (-1) * (f 2).1 + (-1) * (f 3).1 + (-1) * (f 4).1 + (-1) * (f 5).1 + (-1) * (f 6).1 + (-1) * (f 8).1 + (-1) * (f 9).1 + (-1) * (f 10).1 + (2) * γ.1) * h2
  have k9 : (f 9).1 = 0 := by
    linear_combination e5 + e6 + e8 + e10 + ((-1) * (f 0).1 + (-1) * (f 1).1 + (-1) * (f 2).1 + (-1) * (f 3).1 + (-1) * (f 4).1 + (-1) * (f 7).1 + (-1) * (f 9).1 + (-1) * (f 11).1 + (2) * γ.1) * h2
  have k10 : (f 10).1 = γ.1 := by
    linear_combination e3 + e5 + e6 + e7 + e9 + ((-1) * (f 0).1 + (-2) * (f 1).1 + (-1) * (f 2).1 + (-1) * (f 3).1 + (-1) * (f 4).1 + (-1) * (f 5).1 + (-1) * (f 6).1 + (-1) * (f 7).1 + (-1) * (f 8).1 + (-1) * (f 9).1 + (2) * γ.1) * h2
  have k11 : (f 11).1 = 0 := by
    linear_combination e1 + e3 + e5 + e6 + e7 + e8 + ((-1) * (f 0).1 + (-2) * (f 1).1 + (-1) * (f 2).1 + (-2) * (f 3).1 + (-1) * (f 4).1 + (-1) * (f 5).1 + (-1) * (f 6).1 + (-2) * (f 7).1 + (-1) * (f 8).1 + (-1) * (f 9).1 + (3) * γ.1) * h2
  have key : ∀ v, (f v).1 = 0 ∨ (f v).1 = γ.1 := by
    intro v
    fin_cases v
    exacts [Or.inr k0, Or.inl k1, Or.inr k2, Or.inl k3, Or.inr k4, Or.inl k5, Or.inr k6, Or.inl k7, Or.inr k8, Or.inl k9, Or.inr k10, Or.inl k11]
  let H : AddSubgroup ((ZMod 2 × ZMod 2) × ZMod 3) :=
    { carrier := {x | x.1 = 0 ∨ x.1 = γ.1}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, Prod.fst_add] at ha hb ⊢
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;>
          simp [(char2_aux γ.1).1]
      zero_mem' := Or.inl rfl
      neg_mem' := by
        intro a ha
        simp only [Set.mem_ofPred_eq, Prod.fst_neg] at ha ⊢
        rcases ha with ha | ha <;> rw [ha] <;> simp [(char2_aux γ.1).2] }
  have hle : AddSubgroup.closure (Set.range (fun vw : Fin 12 × Fin 12 => f vw.1 - f vw.2)) ≤ H := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    show (f a - f b).1 = 0 ∨ (f a - f b).1 = γ.1
    rw [Prod.fst_sub]
    have hn := (char2_aux γ.1).2
    rcases key a with ha | ha <;> rcases key b with hb | hb <;> rw [ha, hb] <;> simp [hn]
  rw [htop] at hle
  have m1 : (((1, 0), 0) : (ZMod 2 × ZMod 2) × ZMod 3) ∈ H := hle (AddSubgroup.mem_top _)
  have m2 : (((0, 1), 0) : (ZMod 2 × ZMod 2) × ZMod 3) ∈ H := hle (AddSubgroup.mem_top _)
  exact final_aux γ.1 m1 m2
