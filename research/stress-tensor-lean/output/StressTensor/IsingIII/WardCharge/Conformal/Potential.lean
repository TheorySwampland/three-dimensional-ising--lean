module

public import StressTensor.IsingIII.WardCharge.Conformal.Action
public import StressTensor.IsingIII.WardCharge.Conformal.PairValue
import Mathlib.Tactic.Ring

/-! Fusion of an exterior magnetic pair in the scalar and spin terms
of the conformal Ward action. These terms require no differentiation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology
open MagneticPair

variable {K : MixedKernel} {Δ c : ℝ} {k m : ℕ} {x : Config 2 k} {y : Config 2 m}
    {χ : RealTest} {q e f : Point 2}

def potentialPair (Δ : ℝ) (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (g : Generator) (χ : RealTest) (q e : Point 2) (r : ℝ) : ℝ :=
  r ^ (2 * Δ) * potential Δ K x (ends y q e r) A g χ

theorem spinAt_continuous (g : Generator) (A : Fin k → Tensor) (i : Fin k) :
    Continuous (fun x => spinAt g x A i) := by
  have hR : Continuous (rotation g) :=
    (continuous_const (y := g.R)).add ((continuous_const (y := (2 : ℝ))).smul
      ((continuous_id.matrix_vecMulVec (continuous_const (y := g.c))).sub
        ((continuous_const (y := g.c)).matrix_vecMulVec continuous_id)))
  have h := hR.comp (continuous_apply (A := fun _ : Fin k => Point 2) i)
  exact (continuous_const (y := A)).update i
    ((h.matrix_mul continuous_const).sub (continuous_const.matrix_mul h))

theorem weight_continuous (Δ : ℝ) (g : Generator) (χ : RealTest) :
    Continuous (fun a : Position k m => weight Δ g χ a.1 a.2) := by
  have h : Continuous (fun u => χ u * dilation g u) :=
    χ.continuous.mul (dilation_smooth g).continuous
  exact (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    h.comp ((continuous_apply i).comp continuous_fst))).add
      (continuous_const.mul (continuous_finsetSum _ fun j _ =>
        h.comp ((continuous_apply j).comp continuous_snd)))

private theorem weight_ends (Δ : ℝ) (g : Generator) (x : Config 2 k) (y : Config 2 m)
    {r : ℝ} (hp : χ (q + (r / 2) • e) = 0) (hm : χ (q - (r / 2) • e) = 0) :
    weight Δ g χ x (ends y q e r) = weight Δ g χ x y := by
  simp only [weight, ends, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    hp, hm, zero_mul, zero_add]

private theorem potential_cons (Δ c : ℝ) (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (B : Tensor) (g : Generator) (hq : χ q = 0) :
    c * potential Δ K (Fin.cons q x) y (Fin.cons B A) g χ =
      weight Δ g χ x y * (c * K (k+1) m (Fin.cons q x) y (Fin.cons B A)) +
      ∑ i, χ (x i) * (c * K (k+1) m (Fin.cons q x) y (Fin.cons B (spinAt g x A i))) := by
  simp only [potential, weight, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hq,
    zero_mul, zero_add, spinAt_cons]
  rw [mul_add, mul_left_comm c]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm c (χ (x i)) _

private theorem potential_diff (Δ : ℝ) (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (g : Generator) (χ : RealTest) (q e f : Point 2) (r : ℝ)
    (he : weight Δ g χ x (ends y q e r) = weight Δ g χ x y)
    (hf : weight Δ g χ x (ends y q f r) = weight Δ g χ x y) :
    (potentialPair Δ K x y A g χ q e r - potentialPair Δ K x y A g χ q f r) / r ^ 3 =
      weight Δ g χ x y *
        ((normalizedPair Δ K x y A q e r - normalizedPair Δ K x y A q f r) / r ^ 3) +
      ∑ i, χ (x i) * ((normalizedPair Δ K x y (spinAt g x A i) q e r -
        normalizedPair Δ K x y (spinAt g x A i) q f r) / r ^ 3) := by
  simp only [potentialPair, potential, he, hf, normalizedPair_eq, mul_add, Finset.mul_sum]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, add_div, Finset.sum_div]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- A pair outside the velocity support contributes neither an extra
dilation weight nor a spin term. The spectator terms pass to the limit
with both position lists free to move. -/
theorem tendsto_potentialPair (hU : UniformFusion Δ K c) (hK : IsSmoothOffDiagonal K)
    (hs : IsSeparated (Fin.cons q x) y) (hq : (χ : Point 2 → ℝ) =ᶠ[𝓝 q] fun _ => 0)
    (g : Generator) (A : Fin k → Tensor) (he : radius e = 1) (hf : radius f = 1) :
    Tendsto (fun w : ℝ × (Config 2 k × Config 2 m) =>
      (potentialPair Δ K w.2.1 w.2.2 A g χ q e w.1 -
        potentialPair Δ K w.2.1 w.2.2 A g χ q f w.1) / w.1 ^ 3)
      ((𝓝[>] 0) ×ˢ 𝓝 (x,y))
      (𝓝 (c * potential Δ K (Fin.cons q x) y (Fin.cons (Primary.shear e f) A) g χ)) := by
  rw [potential_cons Δ c K x y A _ g hq.eq_of_nhds]
  have hw := (weight_continuous Δ g χ).tendsto (x,y)
  have hP := tendsto_normalizedPair hU hK hs (continuous_const (y := A)) he hf
  have hS (i : Fin k) := tendsto_normalizedPair hU hK hs (spinAt_continuous g A i) he hf
  have hχ (i : Fin k) : Tendsto (fun a : Position k m => χ (a.1 i)) (𝓝 (x,y)) (𝓝 (χ (x i))) :=
    (χ.continuous.comp ((continuous_apply i).comp continuous_fst)).tendsto (x,y)
  refine (((hw.comp tendsto_snd).mul hP).add
    (tendsto_finsetSum _ fun i _ => ((hχ i).comp tendsto_snd).mul (hS i))).congr' ?_
  filter_upwards [tendsto_fst.eventually (near_ends hq e),
    tendsto_fst.eventually (near_ends hq f)] with w h₁ h₂
  exact (potential_diff Δ K w.2.1 w.2.2 A g χ q e f w.1
    (weight_ends Δ g _ _ h₁.1.eq_of_nhds h₁.2.eq_of_nhds)
    (weight_ends Δ g _ _ h₂.1.eq_of_nhds h₂.2.eq_of_nhds)).symm

end StressTensor.IsingIII.WardCharge.Conformal
end
