module

public import UniqueCFT.Lattice.Planar.Spacelike
public import UniqueCFT.Geometry.Pulse.ArmCausal

/-! The only geometric input needed by a moving arm is one spacelike
graph containing the swept semicircles. The zero-length case gives
the scalar algebra by local generation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Set Metric Coupling Geometry.Wedge Geometry.Pulse Pulse
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H) {S : Geometry.Wedge.System H}
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      S.net.alg (develop (ball z r)) = represent e (D.net (ball z r)))
    {T : Translation H} (hT : T.Covariant S.net.alg) (hl : Local S.net.alg)

include hμ hd hT hl

theorem compactTests_of_cap {R L : ℝ} {b c : ℝ → ℝ} {right : Bool}
    (hR : 0 < R) (hL : 0 ≤ L) (hc : Continuous c) (hb : Continuous b)
    (hc₀ : c 0 = 0) (hb₀ : b 0 = 0)
    (hg : 0 < L → ∃ f : Slice, ∀ a ∈ Icc 0 L, ∀ u ∈ Icc (-R) R,
      cap R right a (b a) (c a) u ∈ f.graph) :
    Nonempty (CompactTests S.net (arm R L right b c)) := by
  rcases hL.eq_or_lt with h | h
  · obtain rfl := h
    apply D.compactTests_of_slice (ν := ν) hμ e hd hT hl (isOpen_arm _ _ _ _ _)
      ⟨fun _ => 0, 0, zero_lt_one, LipschitzWith.const 0⟩
    intro x hx
    obtain ⟨hx,hx',_⟩ := (show x ∈ rawArm R 0 right b c from interior_subset hx)
    exact False.elim ((lt_irrefl _) (hx.2.1.trans (by simpa [hb₀] using hx')))
  obtain ⟨f,hf⟩ := hg h
  exact D.compactTests_of_slice (ν := ν) hμ e hd hT hl (isOpen_arm _ _ _ _ _) f
    (arm_causal hf h hR hc hb hc₀ hb₀)

end UniqueCFT.Entropy.Planar.Records
end
