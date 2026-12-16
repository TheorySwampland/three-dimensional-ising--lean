module

public import UniqueCFT.Entropy.Pulse.FlatSeam
public import UniqueCFT.Lattice.Planar.Propagation

/-! A horizontal line on the physical plane is removable. It is enough
to cover each bounded window of the line by one smooth segment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Set Metric Coupling Narrow Geometry.Wedge Geometry.Pulse Pulse
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H) {N : Net H}
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      N.alg (develop (ball z r)) = represent e (D.net (ball z r)))

theorem horizontal_cover (t : ℝ) (i : Patch) : CurveCover (i.window ∩ {z : ℂ | z.im = t}) := by
  obtain ⟨R,hR,hb⟩ := i.bounded.exists_pos_norm_lt
  let γ := fun u : ℝ => (u : ℂ) + t * Complex.I
  have hg : ContDiff ℝ 1 γ := Complex.ofRealCLM.contDiff.add contDiff_const
  refine (CurveCover.smooth (neg_le_self hR.le) hg.contDiffOn).mono ?_
  rintro z ⟨hz,ht⟩
  change z.im = t at ht
  refine ⟨z.re,abs_le.mp ((Complex.abs_re_le_norm z).trans (hb z hz).le), ?_⟩
  simpa only [γ,ht] using Complex.re_add_im z

include hμ hd in
theorem horizontal_removal : HorizontalRemoval N := by
  intro t A T ho h
  apply D.develop_local_curve (ν := ν) hμ e hd (horizontal_cover t) ho
  rintro z ⟨hz,hn⟩
  obtain ⟨V,hV,hp,hT⟩ := h z hz hn
  obtain ⟨r,hr,hs⟩ := exists_small_develop hV hp
  exact ⟨r,hr,(N.mono hs).trans hT⟩

open PulseWord.Algebra

variable {S : Geometry.Wedge.System H} {b L : ℝ}

include hμ in
theorem rail_rejoin
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      S.net.alg (develop (ball z r)) = represent e (D.net (ball z r)))
    (C : CutData S)
    (he : ∀ s : Rails b L, s.Guarded → ∃ u v : ℝ, (∀ y, y ∉ Icc u v → s.g y = 0) ∧
      ∀ x ∈ Icc u v, (0,x,s.g x) ∈ S.net.localRegion (S.net.alg (s.channel ∪ s.upper)))
    {i j : Rails.GuardedPair b L} (hij : i ≤ j) :
    ∃ T, Apart T (S.net.alg j.val.upper) ∧ join T (S.net.alg j.val.upper) =
      (S.net.alg i.val.lower).commutant :=
  (D.propagates (ν := ν) hμ e hd C.covariant).rejoin_of_compact C
    (D.horizontal_removal (ν := ν) hμ e hd) he hij

end UniqueCFT.Entropy.Planar.Records
end
