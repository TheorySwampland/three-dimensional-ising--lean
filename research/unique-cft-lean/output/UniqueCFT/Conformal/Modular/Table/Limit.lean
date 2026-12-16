module

public import UniqueCFT.Conformal.Modular.Table.Reading
public import UniqueCFT.Conformal.Modular.Table.Frame
import UniqueCFT.Conformal.Modular.Limit.Action

/-! All four density actions converge on the same pair of interior tests.
Uniform operator recovery keeps the witness bound independent of every
approximation index and the outer geometry. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Filter Geometry.Wedge Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M P Q X : VonNeumannAlgebra H}

theorem action_limit {N : ℕ → VonNeumannAlgebra H}
    (r : ∀ n, Reading Ω (N n)) (hc : Cyclic M Ω) (hd : Cyclic M.commutant Ω)
    (hi : ∀ n, N n ≤ M)
    (hl : localSpace M Ω ≤ innerLimit (fun n => localSpace (N n) Ω) atTop)
    {B : ℕ → H →L[ℂ] H} {x : H} (hb : ∀ n, B n ∈ N n)
    (hx : Tendsto (fun n => B n Ω) atTop (𝓝 x)) (s : ℝ) :
    Tendsto (fun n => (r n).spec.action Ω s (B n) Ω) atTop (𝓝 (actionFlow hc hd s x)) :=
  Spectrum.action_limit (T := fun n => (r n).spec) hc hd hi
    (fun n => (r n).diagonal) hl hb hx s

theorem Frame.four [TopologicalSpace.SeparableSpace H] (F : Frame Ω P Q X)
    (e : Exhaustion Ω P Q X) (hΩ : ‖Ω‖ = 1)
    {A B E : H →L[ℂ] H} (ha : A ∈ P) (hb : B ∈ P)
    (he : E ∈ (join Q X).commutant) (t : ℝ) :
    Corner.Four Ω (F.modified t (B Ω)) (F.unmodified t (A Ω))
      (F.large t (B Ω)) (F.small t (A Ω)) (E Ω) (‖A‖ * 3 + ‖E‖) (fun n => e.defect hΩ n t) := by
  obtain ⟨a, hpa, hka, hta⟩ := test_recovery e.small Ω ha
  obtain ⟨b, hpb, _, htb⟩ := test_recovery e.small Ω hb
  have hy := action_limit (e.upperRight hΩ) F.full_cyclic F.exterior
    (fun n => join_mono (e.subset n) (e.probe.subset n)) e.joined
    (fun n => le_join_left _ _ (e.nested n (hpb n))) htb t
  have hc := action_limit (e.lowerRight hΩ) F.right_cyclic F.right_cocyclic
    (fun n => join_mono (e.small.subset n) (e.probe.subset n))
    (real_inner (e.small.join_inner e.probe Ω))
    (fun n => le_join_left _ _ (hpa n)) hta t
  have hq := action_limit e.upperLeft F.upper_cyclic F.upper_cocyclic
    e.subset e.upper (fun n => e.nested n (hpb n)) htb t
  have hp := action_limit e.lowerLeft F.cyclic F.reserve.exterior
    e.small.subset (real_inner (e.small.inner Ω)) hpa hta t
  exact ⟨_, _, _, _, hy, hc, hq, hp, Eventually.of_forall fun n =>
    e.witness hΩ n t (hpa n) (hpb n) he (add_le_add (hka n) le_rfl)⟩

end UniqueCFT.Modular.Table
end
