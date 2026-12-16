module

public import UniqueCFT.Conformal.Pressure.Chord
public import UniqueCFT.Conformal.Pressure.Approximation.Detector
public import UniqueCFT.Conformal.Pressure.Representative
public import UniqueCFT.Entropy.Pressure.Continuity

/-!
# Successive unit intervals of a half-sided translation

The four information readings are evaluated on the same detector chart.
Move both starting algebras inward by a strictly positive amount before
approximating the joint vector. Continuity of these four finite readings
then removes the common displacement.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge PulseWord.Algebra Filter Topology Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N F : VonNeumannAlgebra H} {Ω ψ : H}
    {U : Flow (Motion H)} {A : TubeAxis H}

private theorem right_drop
    (hc : ContinuousOn (reading M Ω ψ U) (Ici 0)) :
    Tendsto (fun s => D (conjugate (U s) M) Ω ψ -
      D (conjugate (U 1) (conjugate (U s) M)) Ω ψ) (𝓝[>] 0)
      (𝓝 (D M Ω ψ-D (conjugate (U 1) M) Ω ψ)) := by
  have h₀ : Tendsto (reading M Ω ψ U) (𝓝[>] 0) (𝓝 (reading M Ω ψ U 0)) :=
    (hc 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have ht : Tendsto (fun s : ℝ => 1+s) (𝓝[>] 0) (𝓝[Ici 0] 1) := by
    rw [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds one_pos)]
    simpa only [add_zero,id_eq] using
      (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_add 1
  have h₁ := (hc 1 (mem_Ici.mpr zero_le_one)).tendsto.comp ht
  simpa only [reading, Function.comp_apply, Flow.zero, conjugate_one, Flow.add,
    conjugate_mul] using h₀.sub h₁

theorem HST.successive (h : HST M Ω U A) (k : HST N Ω U A)
    (hψ : ‖ψ‖ = 1) {Z : H →L[ℂ] H}
    (hz : Z ∈ M.commutant) (he : Z Ω = ψ)
    (hl : N ≤ conjugate (U 1) M) (hm : ContinuousOn (reading M Ω ψ U) (Ici 0))
    (hn : ContinuousOn (reading N Ω ψ U) (Ici 0)) :
    D N Ω ψ - D (conjugate (U 1) N) Ω ψ ≤ D M Ω ψ - D (conjugate (U 1) M) Ω ψ := by
  apply le_of_tendsto_of_tendsto (right_drop hn) (right_drop hm)
  filter_upwards [self_mem_nhdsWithin] with s hs
  obtain ⟨v,_,hv,ht⟩ := h.detector_approximation hψ hz he hs
  exact h.ordered_shifted k hl hs hv ht

variable {n : ℕ} [NeZero n] (e : Chart F n)

theorem HST.continuous_detector (h : HST M Ω U A) (hd : e.spectrum.Diagonal Ω)
    (hp : Apart M F) :
    ContinuousOn (reading (algebra n M) (reference e Ω) (joint e Ω) (liftFlow n U)) (Ici 0) :=
  (continuousOn_information h.unit (show Factor F from ⟨n,NeZero.ne n,⟨e⟩⟩)
    hp h.half h.continuous).congr (fun _ ht => (h.detector e hd hp ht).2)

theorem HST.successive_information (h : HST M Ω U A) (k : HST N Ω U A)
    (hd : e.spectrum.Diagonal Ω) (hp : Apart M F)
    (hl : N ≤ conjugate (U 1) M) :
    mutualInfo Ω F N - mutualInfo Ω F (conjugate (U 1) N) ≤
      mutualInfo Ω F M - mutualInfo Ω F (conjugate (U 1) M) := by
  have hq := hp.mono (hl.trans (h.half 1 zero_le_one)) le_rfl
  obtain ⟨Z,hz,he⟩ := joint_representative e h.cyclic hp
  have hl' : algebra n N ≤ conjugate (liftFlow n U 1) (algebra n M) :=
    (algebra_mono n hl).trans_eq (conjugate_algebra n (U 1) M).symm
  have hb := (h.extend e hd hp).successive (k.extend e hd hq) (norm_joint e h.unit) hz he hl'
    (h.continuous_detector e hd hp) (k.continuous_detector e hd hq)
  have hr := (h.detector e hd hp (s := 1) zero_le_one).2
  have hs := (k.detector e hd hq (s := 1) zero_le_one).2
  unfold reading at hr hs
  unfold D at hb
  rwa [hr, hs, (relative_information e h.unit hd hp).2, (relative_information e h.unit hd hq).2] at hb

end UniqueCFT.Entropy.Pressure
end
