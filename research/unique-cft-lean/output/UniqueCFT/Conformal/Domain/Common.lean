module

public import UniqueCFT.Conformal.Domain.UniformBox

/-! The common Hamiltonian and modular graph for a smooth vector
approximated by local bounded operators. The approximants need only
converge on the vacuum, with bounded norms for their adjoints on the
vacuum. No bound on their operator norms enters the estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter Set MeasureTheory UniqueCFT.Modular Geometry.Wedge
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {U : OneParameterUnitaryGroup E} {S : Heat U} {W : Frame U} {G : Tube S 1}
variable {N : VonNeumannAlgebra E} {Ω x : E} {f : ℝ → ℝ} {ι : Type*} {l : Filter ι} [l.NeBot]

/-- Approximation in the joint graph by commutant vacuum vectors.
The real box hypotheses ask only about localization of bounded operators.
The energy-domain and holomorphic requirements on their graph triples
have been removed. -/
theorem common_domain (hΩ : Cyclic N Ω) (hΩ' : Cyclic N.commutant Ω)
    (ha : ∀ t, conjugate (Modular.unitary (standard hΩ hΩ') t) N = N)
    (hv : ∀ t, U.U t Ω = Ω) (hw : ∀ v, W.move 0 0 0 v = v)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hi : ∫ s : ℝ, f s = 1)
    (hx : SmoothVector U x) (A : ι → E →L[ℂ] E) (ht : Tendsto (fun j => A j Ω) l (𝓝 x))
    (hb : ∃ B : ℝ, ∀ᶠ j in l, ‖star (A j) Ω‖ ≤ B)
    (hl : UniformBox W G (vacuumPairs N Ω) (vacuumPairs N.commutant Ω)
      (fun j => A j Ω) (fun j => star (A j) Ω) f)
    (hs : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᶠ j in l, SpacelikeBox W N Ω (A j) f h) :
    (localAction hΩ hΩ' ha).DifferentiableVector x ∧
      (localAction hΩ hΩ' ha).GraphApprox (energy U) U.generatorDomain x := by
  obtain ⟨B, hB⟩ := hb
  let C := max (‖x‖ + 1) B
  have hC : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  have hbound : ∀ᶠ j in l, ‖A j Ω‖ ≤ C ∧ ‖star (A j) Ω‖ ≤ C := by
    filter_upwards [ht.norm.eventually_le_const (lt_add_one ‖x‖), hB] with j hj hj'
    exact ⟨hj.trans (le_max_left _ _), hj'.trans (le_max_right _ _)⟩
  let Q := localSplit hΩ hΩ' ha
  let L := localComplexAction hΩ hΩ' ha
  have hm : EdgeBound Q.minus (vacuumPairs N Ω) := local_edge hΩ hΩ'
  have hp : EdgeBound Q.plus (vacuumPairs N.commutant Ω) := commutant_edge hΩ hΩ'
  obtain ⟨c, hc₀, hphys⟩ := hl.physical Q hm hp (B := C) 1 one_pos
  have hz : (0 : ℝ) ∈ Ioo (-1) 1 := by constructor <;> norm_num
  refine graphApprox_of_local_limits (P := localResolution hΩ hΩ' ha) (S := S)
    hx hf hc hi hC hc₀ ht ?_
  filter_upwards [hs, self_mem_nhdsWithin,
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num) : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1).filter_mono
      nhdsWithin_le_nhds] with h hspace (hh : 0 < h) hh'
  filter_upwards [hbound, hspace] with j hj hsj
  have hp₀ := hphys 0 hz 0 hz 0 hz j hj.1 hj.2 h hh hh'.le
  rw [hw] at hp₀
  have htail := hl.local_tail Q hm hp hf hc j hj.1 hj.2 hh hh'.le
  have hdom := window_mem U (hf.of_le (by simp)) hc hh.ne' (A j Ω)
  have hloc : W.LocalOrbit L (window U f h (A j Ω)) :=
    hsj.localOrbit hv hf.continuous hc rfl
  refine ⟨hj.1, hp₀, ?_⟩
  simpa only [hw] using htail.graphApprox Q L hdom hloc 0 0 0

end UniqueCFT.Diamond.Domain
end
