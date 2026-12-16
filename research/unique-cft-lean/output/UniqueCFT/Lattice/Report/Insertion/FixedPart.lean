module

public import UniqueCFT.Lattice.Report.Insertion.Gain

/-! With the gain variation separated off, the remaining derivative is
compact. Its action is the sum of the (n^3) reverse readings inside
one complete block. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D Response.Block Filter
open scoped Classical Topology

set_option synthInstance.maxHeartbeats 100000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    (B : BlockMap P n w a D.slot D.parameter) {u : Space P.menu.A}

theorem correction_compact (u : Space P.menu.A) : IsCompactOperator (D.correction u) := by
  let v := Projection.bracket w a (D.gainReading u)
  let g := fderiv ℝ D.gain u
  apply (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).mpr
  let S : Set ℝ := Set.Icc (-1) 1
  have hs : S ∈ 𝓝 (g 0) := by
    rw [map_zero]
    exact Icc_mem_nhds (by norm_num) (by norm_num)
  refine ⟨g ⁻¹' S,g.continuous.continuousAt.preimage_mem_nhds hs,
    (fun t : ℝ => t • v) '' S, isCompact_Icc.image (continuous_id.smul continuous_const),?_⟩
  rintro _ ⟨h,hh,rfl⟩
  exact ⟨g h,hh,rfl⟩

theorem fixedPart_compact (hn : 32 ≤ n) (hw : w.value^8 * (3/4) < 1) (hu : u ∈ B.domain) :
    IsCompactOperator (D.fixedPart u) :=
  (D.derivative_compact B hn hw hu).sub (D.correction_compact u)

theorem eventually_correction (w : Weight) (hw : w.value^3 * (3/4) < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
      {a : P.menu.A} (D : Step P n w a) {u : Space P.menu.A}, u ∈ D.inputs →
      ∀ h : Space P.menu.A, D.correction u h =
        Projection.bracket w a (fun x => D.reverse u (D.response x u h 0) x) := by
  filter_upwards [response_inputs_decay w hw] with n hs ν p P a D u hu h
  obtain ⟨_,_,hf⟩ := hs D
  exact D.correction_apply u h hu (hf hu h) w.cube_decay

theorem eventually_fixedPart (w : Weight) (hw : w.value^8 * (3/4) < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
      {a : P.menu.A} (D : Step P n w a) (B : BlockMap P n w a D.slot D.parameter)
      {u : Space P.menu.A}, u ∈ B.domain → ∀ h : Space P.menu.A, D.fixedPart u h =
        ∑ k : Index n, Projection.bracket w a (D.reverse u (source w a h k.val)) := by
  filter_upwards [derivative_bracket w hw,eventually_correction w (cube_rate w hw)]
    with n hd hc ν p P a D B u hu h
  have hu' : u ∈ D.inputs := by rwa [D.inputs_eq_domain B]
  rw [fixedPart,sub_apply,hd D B hu h,hc D hu' h,add_sub_cancel_right]

end UniqueCFT.Report.Radial.Step
end
