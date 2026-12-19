module

public import StressTensor.IsingIII.RadialSpin.Odd.Buffer.Product
public import StressTensor.IsingIII.RadialSpin.Odd.Bind.Basic

/-! Split off one magnetic insertion. Multiplying the remaining bounded
insertions by an exterior L² reading gives a single exterior vector for
every bounded test of the marked point. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open Filter MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Density (magneticProduct magneticProduct_ae)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {n : ℕ} {u : Space μ} {y : Config 2 n} {G : Ambient μ}

/-- Locality of the common test requires only the unmarked insertions
to be inside the prescribed region. -/
theorem isolate_magnetic (hu : Mode hs Δ u) (hr : 0 < r) (i : Fin n) {V : Set (Point 2)}
    (hG : G ∈ localSpace μ V) (hv : ∀ j, j ≠ i → insideAt (y j) r ⊆ V) :
    ∃ H ∈ localSpace μ V, ∀ U : Ambient μ, Bounded U →
      bind U (magneticProduct hμ hs u hu y r) G = bind U (insertAt hμ hs Δ u (y i) r) H := by
  let f := fun j => insertAt hμ hs Δ u (y j) r
  let S := Finset.univ.erase i
  obtain ⟨C, _, hC⟩ := insert_bound hμ hs hu r
  obtain ⟨P, hP, hlocal⟩ := bounded_product (μ := μ) S f (fun j => ⟨C, hC (y j)⟩)
  have hp : P ∈ localSpace μ V :=
    hlocal V fun j hj => localSpace_mono μ (hv j (Finset.ne_of_mem_erase hj))
      (insert_inside hμ hs Δ u (y j) hr)
  have hb : Bounded P := by
    have h := bounded_product_bound (μ := μ) S f (fun _ => C) (fun j => hC (y j))
    refine ⟨∏ _ ∈ S, C, ?_⟩
    filter_upwards [hP, h] with ω hω he
    exact (congrArg abs hω).trans_le he
  refine ⟨Joint.Probe.packet (μ := μ) P G, Joint.Probe.packet_local hb hp hG, ?_⟩
  intro U hU
  rw [bind_integral hU, bind_integral hU]
  apply integral_congr_ae
  filter_upwards [hP, magneticProduct_ae hμ hs hu y r,
    Joint.Probe.packet_ae (μ := μ) (F := P) hb G] with ω he hm hg
  rw [hm, hg, he]
  change U ω * (∏ j, f j ω) * G ω = U ω * f i ω * ((∏ j ∈ S, f j ω) * G ω)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [S, mul_assoc]

end StressTensor.IsingIII.RadialSpin.Odd
end
