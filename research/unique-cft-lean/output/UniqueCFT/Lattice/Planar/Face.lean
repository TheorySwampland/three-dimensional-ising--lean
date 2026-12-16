module

public import UniqueCFT.Geometry.Pulse.FlatFace
public import UniqueCFT.Geometry.Pulse.FlatFrame
public import UniqueCFT.Lattice.Planar.CurveFrame
public import UniqueCFT.Entropy.Planar.Face

/-! The framed development of a flat face can be localized in any
surrounding open set. This is important for a very thin surrounding
region, which need not contain the entire development of that face. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Set Metric Coupling Narrow Geometry.Wedge Geometry.Pulse Pulse
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H) {S : Geometry.Wedge.System H}
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      S.net.alg (develop (ball z r)) = represent e (D.net (ball z r)))

include hμ hd

theorem face_eq (g : Slice) (I : Finset Flat) (a : Flat) (ha : ‖a.linear‖ < 1)
    {V : Set Point} (ho : IsOpen V) :
    S.net.alg (Flat.patch g I a V (a.frame ha)) =
      S.net.alg (a.frame ha '' develop (Flat.window g I a V (a.frame ha))) := by
  apply le_antisymm (S.net.mono inter_subset_left)
  apply D.frame_curve (ν := ν) hμ e hd (a.frame ha).continuous (a.motion S)
    (a.covariant ha S) CurveCover.empty (Flat.window_open g I a _ ho)
  intro z hz
  refine S.net.mem_localRegion_of_open _ (Flat.patch_open g I a (a.frame ha) ho) le_rfl ?_
  exact Flat.region_mem_patch (a.frame_graph ha)
    ((a.frame_mem_graph ha _).mpr (mem_range_self z)) hz.1

theorem face_matrix (g : Slice) (I : Finset Flat) (a : Flat) (ha : ‖a.linear‖ < 1)
    {V : Set Point} (ho : IsOpen V) (hk : IsCompact (closure V)) :
    PulseWord.Algebra.Approximable (S.net.alg (Flat.patch g I a V (a.frame ha))) := by
  rw [D.face_eq (ν := ν) hμ e hd g I a ha ho]
  exact approximable_frame (D.plane_local (ν := ν) hμ e hd) (a.motion S)
    (fun U hu => (a.covariant ha S U hu).symm)
    (Flat.window_open g I a _ ho) (Flat.window_bounded g I a _ hk)

end UniqueCFT.Entropy.Planar.Records
end
