module

public import UniqueCFT.Conformal.Pressure.NotchRegular
public import UniqueCFT.Entropy.Pulse.Trajectory
import Mathlib.Tactic.Linarith

/-! Straight capped tubes have planar duality away from countably
many radii. The travel length may depend monotonically on the radius,
so one exceptional set works for a whole family of meshes and words. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Sweep Set PulseWord

private theorem tube_strict {r t a b : ℝ} (hr : 0 < r) (hrt : r < t) (hab : a ≤ b) :
    closure (tube r 0 a) ⊆ tube t 0 b := by
  have he : closure (tube r 0 a) ⊆
      {z | |z.im| ≤ r ∧ 0-chord r z.im ≤ z.re ∧ z.re ≤ a+chord r z.im} := by
    have hc := (continuous_chord r).comp Complex.continuous_im
    refine closure_minimal (fun _ hz => ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩) ?_
    simp only [ofPred_and]
    exact (isClosed_le Complex.continuous_im.abs continuous_const).inter
      ((isClosed_le (continuous_const.sub hc) Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re (continuous_const.add hc)))
  intro z hz
  obtain ⟨h₁,h₂,h₃⟩ := he hz
  have hh : chord r z.im < chord t z.im := by
    apply Real.sqrt_lt_sqrt
    · exact sub_nonneg.mpr (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h₁ 2)
    · linarith only [pow_lt_pow_left₀ hrt hr.le (by decide : 2 ≠ 0)]
  exact ⟨h₁.trans_lt hrt,by linarith only [h₂,hh],by linarith only [h₃,hh,hab]⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {M : Set ℂ → VonNeumannAlgebra H}

def GoodTube (M : Set ℂ → VonNeumannAlgebra H) (R L : ℝ) : Prop :=
  (M (tube R 0 L)).commutant ≤ M (closure (tube R 0 L))ᶜ

theorem countable_bad_tubes (ho : Notch.Outer M) (hm : Monotone M)
    (f : ℝ → ℝ) (hf : MonotoneOn f (Ioi 0)) :
    {r | 0 < r ∧ 0 ≤ f r ∧ ¬ GoodTube M r (f r)}.Countable := by
  let U (r : ℝ) := tube r 0 (f r)
  have hu : Monotone U := by
    intro r t h
    rcases h.eq_or_lt with he | he
    · exact he ▸ Subset.rfl
    by_cases hr : 0 < r
    · exact subset_closure.trans (tube_strict hr he (hf hr (hr.trans he) he.le))
    exact fun z hz => (hr ((abs_nonneg _).trans_lt hz.1)).elim
  apply (UniqueCFT.Modular.Table.countable_jump (hm.comp hu)).mono
  rintro r ⟨hr,hg,hn⟩ hreg
  have hd : 0 < chord r 0 := chord_pos (by simpa)
  have he : (U r).Nonempty := ⟨0,by
    simp only [U,mem_tube,Complex.zero_im,Complex.zero_re,abs_zero]
    exact ⟨hr,by linarith only [hd],add_pos_of_nonneg_of_pos hg hd⟩⟩
  exact hn (plane_dual_recovery (U := U) ho hreg (window_tube _ _ _).bounded he
    fun t ht => ⟨isOpen_tube _ _ _,tube_strict hr ht (hf hr (hr.trans ht) ht.le)⟩)

theorem countable_bad_mesh (ho : Notch.Outer M) (hm : Monotone M)
    (f : ℝ → ℝ) (hf : MonotoneOn f (Ioi 0)) :
    {r | 0 < r ∧ 0 ≤ f r ∧ ∃ w : Path, ¬ GoodTube M r (duration (f r) w)}.Countable := by
  have h (n : ℕ) := countable_bad_tubes ho hm (fun r => n*f r)
    (fun _ hx _ hy h => mul_le_mul_of_nonneg_left (hf hx hy h) (Nat.cast_nonneg _))
  refine (countable_iUnion h).mono ?_
  rintro r ⟨hr,hp,w,hw⟩
  exact mem_iUnion.mpr ⟨(Path.endpoint w).length,hr,duration_nonneg hp w,hw⟩

end UniqueCFT.Entropy.Pulse
end
