module

public import UniqueCFT.Lattice.Mirror.Rescale

/-! Relative mixing for arbitrary mirror-odd readings of an inner cube.
All estimates concern the actual zero-field Ising law on the free box.
The constants do not depend on either pattern probability. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Filter IsingI.Harnack IsingI.BoxHit Mixing

/-- Boundary prediction and the two-sector crossing argument give
a relative estimate uniform in all readings of the inside and outside. -/
theorem exists_relative_bound (ν : CriticalState) (evenSpin : Bool) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧ ∀ r R : ℕ, 0 < r → b * r ≤ R →
      ∀ i : Fin 3, ∀ᶠ N : ℕ in atTop,
        RelativeBound N i r R evenSpin (C * ((r : ℝ) / R) * channelRatio ν evenSpin r R) := by
  obtain ⟨k, hk, hp⟩ := exists_prediction ν
  obtain ⟨b, C, hb, hC, h⟩ := exists_shell_bound ν evenSpin
  have hk' : 0 < k := by omega
  have hb' : 2 ≤ b * k * k :=
    hk.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hb hk'))
  refine ⟨b * k * k, 4 * C * ((2 * k : ℕ) : ℝ)^10, hb', by positivity, ?_⟩
  intro r R hr hR i
  obtain ⟨s, t, hs, hst, ht, hsk, htk⟩ := separating_radii hk hb hr hR
  have hrs := (Nat.le_mul_of_pos_left _ hk').trans hs
  have hst' := (Nat.le_mul_of_pos_left _ hb).trans hst
  have htR := (Nat.le_mul_of_pos_left _ hk').trans ht
  filter_upwards [h s t (hr.trans_le hrs) hst i] with N hN
  exact (hp r s t R hr hs hst' ht N i evenSpin _ hN).mono
    (shell_cost_rescale ν evenSpin hC hr hrs hsk ((hr.trans_le hrs).trans_le hst') htR htk)

/-- A mirror-odd test pays the extra factor `r / R` on top of the
square root of the density ratio, with arbitrary global spin parity. -/
theorem exists_odd_relative (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧ ∀ r R : ℕ, 0 < r → b * r ≤ R →
      ∀ i : Fin 3, ∀ᶠ N : ℕ in atTop,
        let J := coupling (graph (box N))
        ∀ F H : (↥(box N) → Bool) → ℝ,
          SpinLocal (Mixing.inside (box N) 0 r) F → SpinLocal (outside (box N) 0 R) H →
          (∀ σ, F (σ ∘ (foldedBox N i).flip) = -F σ) →
          |DSS.average J 0 (fun σ => F σ * H σ)| ≤
            C * ((r : ℝ) / R) * Real.sqrt (density ν R / density ν r) *
              DSS.average J 0 (fun σ => |F σ|) * DSS.average J 0 (fun σ => |H σ|) := by
  obtain ⟨b, C, hb, hc, h⟩ := exists_relative_bound ν false
  refine ⟨b, C, hb, hc, ?_⟩
  intro r R hr hR i
  filter_upwards [h r R hr hR i] with N hN
  exact fun F H hf hh ho => hN F H hf hh ho (by simp)

/-- If the inner reading is spin-flip even as well as mirror-odd, the
two crossings give the full density ratio times the extra power `r / R`. -/
theorem exists_even_odd_relative (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧ ∀ r R : ℕ, 0 < r → b * r ≤ R →
      ∀ i : Fin 3, ∀ᶠ N : ℕ in atTop,
        let J := coupling (graph (box N))
        ∀ F H : (↥(box N) → Bool) → ℝ,
          SpinLocal (Mixing.inside (box N) 0 r) F → SpinLocal (outside (box N) 0 R) H →
          (∀ σ, F (σ ∘ (foldedBox N i).flip) = -F σ) →
          (∀ σ, F (fun x => !(σ x)) = F σ) →
          |DSS.average J 0 (fun σ => F σ * H σ)| ≤
            C * ((r : ℝ) / R) * (density ν R / density ν r) *
              DSS.average J 0 (fun σ => |F σ|) * DSS.average J 0 (fun σ => |H σ|) := by
  obtain ⟨b, C, hb, hc, h⟩ := exists_relative_bound ν true
  refine ⟨b, C, hb, hc, ?_⟩
  intro r R hr hR i
  filter_upwards [h r R hr hR i] with N hN
  exact fun F H hf hh ho he => hN F H hf hh ho (fun _ => he)

end UniqueCFT.Mirror
end
