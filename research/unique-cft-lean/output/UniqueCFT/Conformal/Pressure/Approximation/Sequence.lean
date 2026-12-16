module

public import UniqueCFT.Conformal.Pressure.Approximation.Normalization
public import UniqueCFT.Conformal.Pressure.Approximation.Graph

/-! Simultaneous approximation of a vector and its form energy with
finite relative entropy on the outer two algebras. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Approximation

open Diamond.Domain Geometry.Wedge Filter Set MeasureTheory
open scoped InnerProductSpace ENNReal Topology Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : TubeAxis H} {U : Flow (Motion H)} {M N : VonNeumannAlgebra H}
    {Ω ξ : H} {K s r : ℝ}

theorem sequence_of_closure (h : HST M Ω U A) (hx : ‖ξ‖ = 1) (hs : 0 < s)
    {P : ℝ → Prop} (hd : ξ ∈ closure (testSet M Ω P)) :
    ∃ v : ℕ → H, Tendsto v atTop (𝓝 ξ) ∧
      Tendsto (fun n => cost A (v n)) atTop (𝓝 (cost A ξ)) ∧
      ∀ n, ‖v n‖ = 1 ∧ cost A (v n) ≠ ⊤ ∧ FiniteD M.commutant Ω (v n) ∧
        FiniteD (conjugate (U s) M) Ω (v n) ∧
        ∃ K : ℝ, P K ∧ Dominated (conjugate (U s) M) Ω (v n) (2*K) := by
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp (graph_closure h hx hs hd)
  let w : ℕ → H := fun n => (f n).1
  have hw : Tendsto w atTop (𝓝 ξ) := ht.fst_nhds
  have hc : Tendsto (fun n => cost A (w n)) atTop (𝓝 (cost A ξ)) :=
    ht.snd_nhds.congr fun n => (hf n).2.1.symm
  refine ⟨fun n => rescale (w n), rescale_limit hx hw, cost_rescale_limit h.positive hx hw hc,
    fun n => ?_⟩
  obtain ⟨hn,he,hc',⟨K,hK,hP,h₁⟩,L,hL,h₂⟩ := hf n
  have hu := rescale_norm hn
  have hK' := h₁.rescale hn hK
  refine ⟨hu, ?_, (h₂.rescale hn hL).finite h.unit hu,
    hK'.finite h.unit hu, K, hP, hK'⟩
  rw [cost_rescale h.positive]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (he ▸ hc')

end UniqueCFT.Entropy.Pressure.Approximation
end
