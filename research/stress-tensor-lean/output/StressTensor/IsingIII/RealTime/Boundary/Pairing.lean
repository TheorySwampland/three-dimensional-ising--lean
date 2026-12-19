module

public import StressTensor.IsingIII.RealTime.Boundary.Line
public import StressTensor.IsingIII.RealTime.PointLimit.Heat

/-! The scalar boundary values in the two orders are exactly the
point forms with a time-averaged insertion on opposite sides. Their
common limit yields the first commutator identity on heated vectors. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Boundary

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped InnerProductSpace ComplexConjugate SchwartzMap
open Transverse
open scoped Topology
open scoped ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p) (y : Place) (i j : Fin 3)
    (B : GNS.space R →L[ℂ] GNS.space R) (ξ η : GNS.space R)
    {H r d δ s t : ℝ} {w k : ℂ}
    {K : ℝ} {χ : ℝ → ℝ}

/-- A common disk of continuation in the relative time is enough.
The two external damping times need not coincide. -/
theorem pairing (hB : IsSelfAdjoint B) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hr : 0 < r) (hs : ∀ t ∈ tsupport χ, |t| < r) (hR : r < H) (hK : r < K) (hd : r < d)
    (hg : ∀ w : ℝ, r < w → ∃ F, Glued D M y i j B ξ η (hr.trans hR) (w+r) d F) :
    D.point M y i j (Average.op (evolution R) B hχ.continuous hc ((timeHeat R).T H ξ))
        ((timeHeat R).T (K+r) η) =
      D.point M y i j ((timeHeat R).T H ξ)
        (Average.op (evolution R) B hχ.continuous hc ((timeHeat R).T (K+r) η)) := by
  have hH := hr.trans hR
  have hk := hr.trans hK
  have hP := add_pos hk hr
  obtain ⟨G,hG,hF⟩ := regular D M y i j B ξ η hH hr hR hd hg
  let V := Average.op (evolution R) B hχ.continuous hc
  let X := (timeHeat R).T H ξ
  let Y := (timeHeat R).T (K+r) η
  have hx : Smooth R X := smooth_heat (spectrum R) hH ξ
  have hy : Smooth R Y := smooth_heat (spectrum R) hP η
  have hu : Smooth R (V X) := Average.smooth (evolution R) B hχ hc hx
  have hv : Smooth R (V Y) := Average.smooth (evolution R) B hχ hc hy
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have h₀ (x : GNS.space R) (hx₀ : Smooth R x) :
      Tendsto (fun _ : ℝ => graphNorm 5 (x - x)) (𝓝[>] 0) (𝓝 0) :=
    PointLimit.graph_of_power (x := fun _ => x) hx₀
      (Eventually.of_forall fun _ => hx₀) tendsto_const_nhds
  have hL := D.point_tendsto M y i j
    (x := fun s => (timeHeat R).T s (V ((timeHeat R).T (H-s) ξ))) (y := fun _ => Y) hu hy
    (hp.mono fun _ h => smooth_heat (spectrum R) h _) (Eventually.of_forall fun _ => hy)
    (PointLimit.heat_average B hχ hc hH ξ 5) (h₀ Y hy)
  have hT := D.point_tendsto M y i j (x := fun _ => X) (y := fun s => (timeHeat R).T s (V Y))
    hx hv (Eventually.of_forall fun _ => hx) (hp.mono fun _ h => smooth_heat (spectrum R) h _)
    (h₀ X hx) (PointLimit.heat_zero hv 5)
  have hl := Glue.left_limit hG hF hχ.continuous hc hs hK
  have ht := Glue.right_limit hG hF hχ.continuous hc hs hK
  refine (tendsto_nhds_unique hL (hl.congr' ?_)).trans (tendsto_nhds_unique (ht.congr' ?_) hT)
  · filter_upwards [hp, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hH)] with s h₁ h₂
    exact left_integral D M y i j B ξ η hH hr hP hB hχ.continuous hc h₁ (sub_pos.mpr h₂) hk.le
  · filter_upwards [hp] with s h₁
    exact right_integral D M y i j B ξ η hH hr hP hχ.continuous hc h₁

end StressTensor.IsingIII.RealTime.Boundary
end
