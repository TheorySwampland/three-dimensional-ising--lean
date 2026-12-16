module

public import UniqueCFT.Analysis.Rigidity.Profile.PowerDescent
public import UniqueCFT.Analysis.Rigidity.Profile.RadialHigh

/-! The two-mark lattice profile needs only arbitrary decay at
unspecified pure orders and a rapidly decreasing dilation discrepancy.
This yields the full mixed bounds with a fixed polynomial loss. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {b : ℕ} {C : V ≃L[ℝ] V} {f : Grid ι → V}

theorem radial_mixed (hb : 2 ≤ b)
    (hd : ∃ P : ℕ, ∀ p, Control (radial ι) P p (drift b C f)) (hh : High f) :
    ∃ Q : ℕ, ∀ l : List ι, Control (radial ι) Q l.length (diff l f) := by
  have hw : StencilWeight b (extent (ι := ι)) :=
    ⟨fun z => le_add_of_nonneg_right (norm_nonneg _),fun h => block_extent h,parent_extent hb⟩
  have hu : ∃ P : ℕ, ∀ p, AtPower extent P p (drift b C f) := by
    refine ⟨0,fun p => ?_⟩
    simpa only [AtPower,pow_zero,mul_one] using radial_drift hd p
  have hv : ∃ P : ℕ, ∀ p i, ∃ n : ℕ, AtPower extent P p (diff (List.replicate n i) f) := by
    refine ⟨0,fun p i => ?_⟩
    simpa only [AtPower,pow_zero,mul_one] using hh p i
  obtain ⟨Q,hQ⟩ := hw.upgrade hb hu hv
  refine ⟨Q,fun l => ?_⟩
  obtain ⟨K,hK,hf⟩ := hQ l
  refine ⟨K,hK,fun z hz => ?_⟩
  rw [le_div_iff₀' (pow_pos (zero_lt_one.trans_le hz) _)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (show ‖realPoint z‖ ≤ extent z from le_add_of_nonneg_left zero_le_one) _)
    (norm_nonneg _)).trans (hf z)

theorem radial_pure (hb : 2 ≤ b)
    (hd : ∃ P : ℕ, ∀ p, Control (radial ι) P p (drift b C f)) (hh : High f) :
    ∃ Q : ℕ, ∀ p i, Control (radial ι) Q p (diff (List.replicate p i) f) := by
  obtain ⟨Q,hQ⟩ := radial_mixed hb hd hh
  exact ⟨Q,fun p i => by simpa only [List.length_replicate] using hQ (List.replicate p i)⟩

theorem radial_scheme (hb : 2 ≤ b)
    (hd : ∃ P : ℕ, ∀ p, Control (radial ι) P p (drift b C f)) (hh : High f) :
    Scheme b (radial ι) C f := ⟨hb,hd,radial_pure hb hd hh⟩

end UniqueCFT.Rigidity.Profile
end
