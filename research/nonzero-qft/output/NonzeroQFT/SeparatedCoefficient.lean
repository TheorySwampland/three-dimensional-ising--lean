module

public import NonzeroQFT.ContactSeparatedKernel
public import NonzeroQFT.ContactWickPointwise
public import NonzeroQFT.CurrentStep
public import NonzeroQFT.OddMoment

/-! Uniform cutoff densities on compact sets of separated insertions. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

/-- On a compact set of separated insertions each pair in a Wick pairing costs at
most a constant times the product of its two cell volumes. -/
theorem CriticalState.separated_coefficient_bound (ν : CriticalState)
    (n : ℕ) (R δ : ℝ) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ z : Fin n → Site,
      (∀ i, ‖latticePoint (N : ℝ)⁻¹ (z i)‖ ≤ R) →
      (∀ i j, i ≠ j → δ ≤ dist (latticePoint (N : ℝ)⁻¹ (z i)) (latticePoint (N : ℝ)⁻¹ (z j))) →
      ‖cutoffSpinCorrelation ν selectionProbe (N : ℝ)⁻¹ z‖ ≤ C * ((N : ℝ)⁻¹)^(3*n) := by
  obtain ⟨D, hD, hpair⟩ := ν.exists_contactKernel_separated_bound_of_norm R δ hR hδ
  rcases Nat.even_or_odd n with hev | hod
  · obtain ⟨k, hk⟩ := hev
    rw [show n = k*2 by omega]
    let I := Fin k × Fin 2
    let e : I ≃ Fin (k*2) := finProdFinEquiv
    let b := ((2 : ℝ)^k * k.factorial)⁻¹
    let P := Equiv.Perm I
    let C := b * (Fintype.card P : ℝ) * D^k
    refine ⟨C, by dsimp [C,b]; positivity, ?_⟩
    intro N hN z hz hsep
    let a := (N : ℝ)⁻¹
    have ha : 0 < a := inv_pos.mpr (Nat.cast_pos.mpr hN)
    have hw := (hasFreeBoxWickBound criticalBeta_nonneg).hasSpinWickBound ν.property
    have h := hw.norm_cutoff_le_contactKernel hN k (z ∘ e)
    have he : (z ∘ e) ∘ (finProdFinEquiv : Fin k × Fin 2 ≃ Fin (k*2)).symm = z := by
      funext i; exact congrArg z (e.apply_symm_apply i)
    rw [he] at h
    refine h.trans ?_
    have hprod (π : P) :
        (∏ l : Fin k, contactKernel ν N (z (e (π (l,0)))) (z (e (π (l,1))))) ≤
          (D*a^6)^k := by
      calc
        _ ≤ ∏ _ : Fin k, D*a^6 := by
          apply Finset.prod_le_prod₀ (fun _ _ => contactKernel_nonneg _ _ _ _)
          intro l _
          apply hpair N hN _ _ (hz _) (hz _) (hsep _ _ ?_)
          intro heq
          have hxy := π.injective (e.injective heq)
          exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd hxy)
        _ = _ := by simp
    calc
      _ ≤ b * ∑ _π : P, (D*a^6)^k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => hprod π) (by dsimp [b]; positivity)
      _ = C*a^(3*(k*2)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, ← pow_mul, C]
        rw [show 6*k = 3*(k*2) by omega]
        ring
  · refine ⟨0, le_rfl, fun N _ z _ _ => ?_⟩
    simp [cutoffSpinCorrelation, spinTupleMoment_eq_zero_of_odd ν hod z]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
