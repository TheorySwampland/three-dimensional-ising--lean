module

public import UniqueCFT.Entropy.Planar.Diagonal.Approx
import UniqueCFT.Geometry.Wedge.Translation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Countably many bounded transforms generate any concrete algebra on
a separable Hilbert space. The topology is represented by values on a
dense sequence of vectors. Separability in operator norm is not needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Set TopologicalSpace Double
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a : H →L[ℂ] H} {X Y : VonNeumannAlgebra H}

/-- Recover an operator in norm from rescaled graph projections. -/
theorem tendsto_scaled_clip (a : H →L[ℂ] H) :
    Tendsto (fun n : ℕ => (1/((n : ℝ)+1))⁻¹ • clip ((1/((n : ℝ)+1)) • a)) atTop (𝓝 a) := by
  let s (n : ℕ) := 1/((n : ℝ)+1)
  have hs (n : ℕ) : 0 < s n := by unfold s; positivity
  have he (n : ℕ) :
      ‖(s n)⁻¹ • clip (s n • a) - a‖ ≤ s n ^ 2 * ‖a‖ ^ 3 := by
    have hsub : a - (s n)⁻¹ • clip (s n • a) = (s n)⁻¹ • (s n • a - clip (s n • a)) := by
      rw [smul_sub,inv_smul_smul₀ (hs n).ne']
    rw [norm_sub_rev,hsub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hs n))]
    refine (mul_le_mul_of_nonneg_left (clip_error (s n • a)) (inv_pos.mpr (hs n)).le).trans_eq ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hs n),mul_pow,pow_succ' (s n),← mul_assoc,
      inv_mul_cancel_left₀ (hs n).ne']
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) he
  have h₀ : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [zero_pow (by decide : 2 ≠ 0),zero_mul] using (h₀.pow 2).mul_const (‖a‖ ^ 3)

theorem le_of_clips (h : ∀ a ∈ X, clip a ∈ Y) : X ≤ Y := by
  intro a ha
  rw [← Y.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro T hT
  have ht := tendsto_scaled_clip a
  apply tendsto_nhds_unique_of_eventuallyEq (ht.const_mul T) (ht.mul_const T)
  exact Eventually.of_forall fun _ =>
    (VonNeumannAlgebra.mem_commutant_iff.mp hT _
      (Uniform.smul_mem_real (h _ (Uniform.smul_mem_real ha _)) _)).symm

variable [SeparableSpace H]

/-- Only the images of the bounded transforms need a countable dense
family. The original operators chosen in the algebra can be unbounded
as a family. -/
theorem exists_clipped_generators (X : VonNeumannAlgebra H) :
    ∃ a : ℕ → H →L[ℂ] H, (∀ n, a n ∈ X) ∧
      ∀ Y : VonNeumannAlgebra H, (∀ n, clip (a n) ∈ Y) → X ≤ Y := by
  let v := denseSeq H
  let F (x : X) (i : ℕ) := clip x.val (v i)
  have : Nonempty X := ⟨⟨0,zero_mem _⟩⟩
  have : Nonempty (range F) := (range_nonempty F).to_subtype
  let z := denseSeq (range F)
  choose u hu using fun n => (z n).property
  refine ⟨fun n => (u n).val,fun n => (u n).property,?_⟩
  intro Y hy
  apply le_of_clips
  intro a ha
  let x : X := ⟨a,ha⟩
  let w : range F := ⟨F x,mem_range_self x⟩
  obtain ⟨y,ht,he⟩ := mem_closure_iff_seq_limit.mp (denseRange_denseSeq (range F) w)
  choose k hk using ht
  have hval : Tendsto (fun n => F (u (k n))) atTop (𝓝 (F x)) := by
    apply ((continuous_subtypeVal.tendsto w).comp he).congr'
    apply Eventually.of_forall
    intro n
    exact (congrArg Subtype.val (hk n)).symm.trans (hu _).symm
  apply Geometry.Wedge.mem_of_strong (l := atTop) (A := fun n => clip (u (k n)).val)
    (Eventually.of_forall fun n => hy (k n))
  exact strong_of_dense (denseRange_denseSeq H) zero_le_one (fun _ => clip_norm _)
    (tendsto_pi_nhds.mp hval)

end UniqueCFT.Entropy.PulseWord.Algebra
end
