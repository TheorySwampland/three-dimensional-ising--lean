module

public import StressTensor.Cone.Annulus
public import StressTensor.Cone.Mass
public import StressTensor.Shear.Matrix.Continuous
import Mathlib.Tactic.Linarith

/-! Uniform approximation of a separated matrix value. Both the
centers and the smoothing radius may vary in a small neighborhood. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter Metric MeasureTheory UniqueCFT.Radial StressTensor.Orbit StressTensor.Shear
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ t ε : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {x y u : Space μ} {n : ℕ} {q : Config 2 n}

theorem control (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    (hx : Mode hcf.1 3 x) (hy : Mode hcf.1 3 y) (hu : Mode hcf.1 Δ u)
    (seed : Seed) (hq : Function.Injective q) (ha : ∀ i, q i ∈ annulus t) (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ (s : ℝ) (hs : 0 < s), s ≤ δ →
      ∀ z : Config 2 n, dist z q ≤ δ →
      (∀ i, tsupport ⇑(bump seed s hs (z i)) ⊆ annulus t) ∧
      (∀ i j, i ≠ j → Disjoint (tsupport ⇑(bump seed s hs (z i)))
        (tsupport ⇑(bump seed s hs (z j)))) ∧
      ∀ w, UniqueCFT.productWeight (fun i => bump seed s hs (z i)) w ≠ 0 →
        |Element.matrix hμ hcf.1 x y u (List.ofFn w) -
          Element.matrix hμ hcf.1 x y u (List.ofFn q)| ≤ ε := by
  have hc := Element.continuous hμ hcf hx hy hu hq (fun i => annulus_ne_zero (ha i))
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (Metric.tendsto_nhds.mp hc ε he)
  have h2 : Tendsto (fun δ : ℝ => δ + δ) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,zero_add] using (tendsto_id (α := ℝ) (x := 𝓝 0)).add tendsto_id
  filter_upwards [h2.eventually (small_balls (annulus_open t) ha),
    h2.eventually (disjoint_balls hq),h2.eventually (gt_mem_nhds hr)] with δ hA hD hδ
  intro s hs hl z hz
  have hsub (i : Fin n) : tsupport ⇑(bump seed s hs (z i)) ⊆ closedBall (q i) (δ+δ) := by
    intro w hw
    exact mem_closedBall.mpr ((dist_triangle _ (z i) _).trans
      (add_le_add ((mem_closedBall.mp (bump_subset seed hs _ hw)).trans hl)
        ((dist_pi_le_iff (hs.le.trans hl)).mp hz i)))
  refine ⟨fun i => (hsub i).trans (hA i),fun i j hij => (hD i j hij).mono (hsub i) (hsub j),?_⟩
  intro w hw
  have h : dist w q ≤ r := (dist_triangle w z q).trans
    ((add_le_add ((bump_product_dist seed hs hw).trans hl) hz).trans (le_of_lt hδ))
  have hh := hb (mem_closedBall.mpr h)
  exact (Real.dist_eq _ _ ▸ hh : |Element.matrix hμ hcf.1 x y u (List.ofFn w) -
    Element.matrix hμ hcf.1 x y u (List.ofFn q)| < ε).le

end StressTensor.Cone
end
