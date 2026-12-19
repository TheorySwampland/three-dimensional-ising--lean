module

public import StressTensor.IsingIII.WardCharge.Conformal.Integral
import StressTensor.IsingIII.WardCharge.Swap

/-! A fixed stress window can be kept while the other insertions move.
Take the compact image of a neighborhood of the limiting background
times the entire closed support of the window. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology

/-- Uniform convergence on a product and joint continuity on its central
slice allow a moving first parameter, uniformly in the compact second one. -/
private theorem moving_uniform {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {U : Set X} {S : Set Y} {l : Filter ι} {F : ι → X × Y → ℝ} {f : X × Y → ℝ}
    (hU : U ∈ 𝓝 x) (hS : IsCompact S) (h : TendstoUniformlyOn F f l (U ×ˢ S))
    (hc : ∀ y ∈ S, ContinuousAt f (x,y)) :
    TendstoUniformlyOn (fun z : ι × X => fun y => F z.1 (z.2,y))
      (fun y => f (x,y)) (l ×ˢ 𝓝 x) S := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hv : ∀ᶠ a in 𝓝 x, ∀ y ∈ S, dist (f (x,y)) (f (a,y)) < ε / 2 := by
    refine hS.eventually_forall_of_forall_eventually fun y hy => ?_
    have h₁ : Tendsto (fun z : X × Y => f (x,z.2)) (𝓝 (x,y)) (𝓝 (f (x,y))) :=
      (hc y hy).tendsto.comp ((continuous_const.prodMk continuous_snd).tendsto (x,y))
    exact (h₁.dist (hc y hy).tendsto).eventually_lt_const (by rw [dist_self]; exact half_pos hε)
  have hu := Metric.tendstoUniformlyOn_iff.mp h (ε / 2) (half_pos hε)
  have hn : ∀ᶠ a in 𝓝 x, a ∈ U := hU
  filter_upwards [hu.prod_mk (hn.and hv)] with z hz y hy
  exact (dist_triangle _ (f (z.2, y)) _).trans_lt
    ((add_lt_add (hz.2.2 y hy) (hz.1 (z.2, y) ⟨hz.2.1, hy⟩)).trans_eq (add_halves ε))

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {Δ c : ℝ} {k m : ℕ} {x : Config 2 k} {y : Config 2 m}
    {g : Generator} {χ : RealTest} {q e f : Point 2}

/-- The pair law holds uniformly over the integration variable, even
along arbitrary simultaneous perturbations of both species of spectators. -/
theorem uniform_window (hU : UniformFusion Δ K c) (hl : HasSeparatedLimit ν z ℓ K)
    (hK : IsSmoothOffDiagonal K) (hH : IsTensorTest (strainWindow g χ))
    (hw : ∀ u ∈ tsupport (strainWindow g χ), IsSeparated (Fin.cons u (Fin.cons q x)) y)
    (A : Fin k → Tensor) (he : radius e = 1) (hf : radius f = 1) :
    TendstoUniformlyOn (fun w : ℝ × (Config 2 k × Config 2 m) => fun u =>
      (w.1 ^ (2 * Δ) * integrand K w.2.1 (ends w.2.2 q e w.1) A g χ u -
        w.1 ^ (2 * Δ) * integrand K w.2.1 (ends w.2.2 q f w.1) A g χ u) / w.1 ^ 3)
      (fun u => c * integrand K (Fin.cons q x) y (Fin.cons (Primary.shear e f) A) g χ u)
      ((𝓝[>] 0) ×ˢ 𝓝 (x,y)) (tsupport (strainWindow g χ)) := by
  let S := tsupport (strainWindow g χ)
  let X := Config 2 k × Config 2 m
  let addQ : X → Config 2 (k + 1) × Config 2 m := fun a => (Fin.cons q a.1, a.2)
  have hq : Continuous addQ :=
    (continuous_const.finCons (A := fun _ : Fin (k + 1) => Point 2) continuous_fst).prodMk
      continuous_snd
  have hn : ∀ᶠ a : X in 𝓝 (x,y), ∀ u ∈ S, IsSeparated (Fin.cons u (Fin.cons q a.1)) a.2 :=
    (hq.tendsto (x,y)).eventually (window_joint_nhds hH hw)
  obtain ⟨U, ⟨hN, hC⟩, hsep⟩ := (compact_basis_nhds (x,y)).mem_iff.mp hn
  let W : X × Point 2 → Config 2 (k + 1) × Config 2 m × (Fin (k + 1) → Tensor) :=
    fun w => (Fin.cons w.2 w.1.1, w.1.2, Fin.cons (strainWindow g χ w.2) A)
  have ht : Continuous (strainWindow g χ) :=
    continuous_pi fun i => continuous_pi fun j => (hH.2.2 i j).continuous
  have hW : Continuous W :=
    (continuous_snd.finCons (A := fun _ : Fin (k + 1) => Point 2) continuous_fst.fst).prodMk
      (continuous_fst.snd.prodMk ((ht.comp continuous_snd).finCons
        (A := fun _ : Fin (k + 1) => Tensor) (continuous_const (y := A))))
  have hs : ∀ b ∈ W '' (U ×ˢ S), IsSeparated (Fin.cons q b.1) b.2.1 := by
    rintro _ ⟨w, hw', rfl⟩
    exact separated_swap (hsep hw'.1 w.2 hw'.2)
  have h := hU q _ ((hC.prod hH.1.isCompact).image hW) hs e f he hf
  let L := fun w : X × Point 2 =>
    c * integrand K (Fin.cons q w.1.1) w.1.2 (Fin.cons (Primary.shear e f) A) g χ w.2
  have hL : ∀ u ∈ S, ContinuousAt L ((x,y), u) := by
    intro u _
    exact continuousAt_const.mul ((integrand_joint hK hH hw (Fin.cons (Primary.shear e f) A) u).comp
      (x := ((x,y),u)) (f := fun w : X × Point 2 => (addQ w.1,w.2))
      ((hq.comp continuous_fst).prodMk continuous_snd).continuousAt)
  refine moving_uniform hN hH.1.isCompact
    (((h.comp W).mono (Set.subset_preimage_image W (U ×ˢ S))).congr_right ?_) hL
  intro w hw'
  exact congrArg (c * ·) (kernel_swap hl (hsep hw'.1 w.2 hw'.2)
    (strainWindow g χ w.2) (Primary.shear e f) A).symm

end StressTensor.IsingIII.WardCharge.Conformal
end
