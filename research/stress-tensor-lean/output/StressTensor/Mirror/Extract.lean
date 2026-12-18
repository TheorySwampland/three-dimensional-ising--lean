module

public import StressTensor.Mirror.Sector

/-! Simultaneous weak extraction of two bounded lattice observations on
the same realization. Arbitrary initial indices are discarded before
taking reciprocal radii, without imposing a mesh convention. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Coupling
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {u v : ℕ → Ambient ν} {t : ℕ → ℝ}

theorem realization_of_radii (hf : IsFullScalingLimit ν p μ) (ht : Tendsto t atTop atTop) :
    ∃ (w : ℕ → ℕ), Tendsto w atTop atTop ∧
      Nonempty (Realization ν p (fun j => (t (w j))⁻¹) μ) := by
  obtain ⟨n, hn⟩ := eventually_atTop.1 (ht.eventually (eventually_gt_atTop 0))
  let a (j : ℕ) := (t (j + n))⁻¹
  have ha : IsVanishingMesh a := ⟨fun j => inv_pos.mpr (hn _ (Nat.le_add_left _ _)),
    tendsto_inv_atTop_zero.comp (ht.comp (tendsto_add_atTop_nat n))⟩
  obtain ⟨w, hw, hr⟩ := exists_realization (ν := ν) (hf.isSubsequentialScalingLimit ha)
  exact ⟨fun j => w j + n, (tendsto_add_atTop_nat n).comp hw.tendsto_atTop, hr⟩

theorem extract_one (r : Realization ν p a μ) (hb : ∀ j, ‖u j‖ ≤ 1) :
    ∃ (w : ℕ → ℕ) (x : Lp ℝ 2 μ.toMeasure) (hw : Tendsto w atTop atTop),
      ‖x‖ ≤ 1 ∧ WeakReading (r.comp hw) (u ∘ w) x := by
  have := field_separable μ
  obtain ⟨w, x, hw, hx, h⟩ := Kernel.extract (bulkMap μ) (u := fun j => lifted r j (u j))
    (M := 1) (fun j => ((lifted r j).norm_map _).trans_le (hb j))
  exact ⟨w, x, hw.tendsto_atTop, hx, h⟩

/-- Both vectors and all later projections use the same common sample.
There is no independent choice of subsequence for the two sources. -/
theorem extract_pair (hf : IsFullScalingLimit ν p μ) (ht : Tendsto t atTop atTop)
    (hu : ∀ j, ‖u j‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    ∃ (w : ℕ → ℕ) (r : Realization ν p (fun j => (t (w j))⁻¹) μ)
      (x y : Lp ℝ 2 μ.toMeasure), Tendsto w atTop atTop ∧
      ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ WeakReading r (u ∘ w) x ∧ WeakReading r (v ∘ w) y := by
  obtain ⟨s, hs, ⟨r⟩⟩ := realization_of_radii (ν := ν) hf ht
  obtain ⟨k, x, hk, hx, hw⟩ := extract_one r (u := u ∘ s) (fun j => hu _)
  obtain ⟨l, y, hl, hy, hw'⟩ := extract_one (r.comp hk) (u := v ∘ s ∘ k) (fun j => hv _)
  exact ⟨s ∘ k ∘ l, (r.comp hk).comp hl, x, y, hs.comp (hk.comp hl),
    hx, hy, hw.comp hl, hw'⟩

end StressTensor.Mirror
end
