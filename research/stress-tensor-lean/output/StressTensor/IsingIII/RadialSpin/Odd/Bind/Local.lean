module

public import StressTensor.IsingIII.RadialSpin.Odd.Bind.Continuity

/-! A local identity for single tests extends to a pair of L² readings.
Only the radial insertions themselves need essential bounds. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {μ : FieldLaw} {U V F G : Ambient μ} {A : Set (Point 2)}

theorem bind_middle_inner (hU : Bounded U) (F G : Ambient μ) :
    bind U F G = ⟪F, Joint.Probe.packet (μ := μ) U G⟫ := by
  rw [bind_swap hU, bind, real_inner_comm]

theorem bind_local_right (hU : Bounded U) (hu : U ∈ localSpace μ A)
    (hF : F ∈ localSpace μ A) (hG : ∀ Y ∈ localSpace μ A, ⟪Y, G⟫ = 0) :
    bind U F G = 0 :=
  hG _ (Joint.Probe.packet_local hU hu hF)

theorem bind_local_left (hU : Bounded U) (hu : U ∈ localSpace μ A)
    (hG : G ∈ localSpace μ A) (hF : ∀ Y ∈ localSpace μ A, ⟪Y, F⟫ = 0) :
    bind U F G = 0 := by
  rw [bind_swap hU, bind_local_right hU hu hG hF]

/-- Two bounded insertions with the same local projection are indistinguishable
by a pair of local readings, even when their product is only in L¹. -/
theorem bind_eq_of_local (hU : Bounded U) (hV : Bounded V)
    (h : ∀ Y ∈ localSpace μ A, ⟪U, Y⟫ = ⟪V, Y⟫)
    (hF : F ∈ localSpace μ A) (hG : G ∈ localSpace μ A) :
    bind U F G = bind V F G := by
  rw [bind_middle_inner hU, bind_middle_inner hV]
  refine Joint.Probe.test_bounded ?_ hF
  intro Z hZ hb
  rw [← bind_middle_inner hU, ← bind_middle_inner hV, bind_inner hU hb, bind_inner hV hb]
  exact h _ (Joint.Probe.packet_local hb hZ hG)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {Δ d r R : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {x : Point 2} {u : Space μ}

theorem bind_insert_pair (hu : Mode hcf.1 d u) (hr : 0 < r) (hb : r ≤ R)
    (hF : F ∈ localSpace μ (outsideAt x R)) (hG : G ∈ localSpace μ (outsideAt x R)) :
    bind (insertAt hμ hcf.1 d u x r) F G = bind (insertAt hμ hcf.1 d u x R) F G :=
  bind_eq_of_local (insert_bounded hμ hcf.1 hu x r) (insert_bounded hμ hcf.1 hu x R)
    (fun _ hY => insert_pair hμ hcf hu hr hb hY) hF hG

end StressTensor.IsingIII.RadialSpin.Odd
end
