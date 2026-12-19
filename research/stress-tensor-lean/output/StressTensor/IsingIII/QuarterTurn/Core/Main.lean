module

public import StressTensor.IsingIII.QuarterTurn.Transport
public import StressTensor.IsingIII.QuarterTurn.Core.Point

/-! The unscaled exterior words determine both the domain and the
value of the closed quarter turn. Pairings are needed only on one
open box per order. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn

open Filter UniqueCFT
open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace
open UniqueCFT.GNS.Spectrum
open UniqueCFT.Modular (standard)
open UniqueCFT.Modular.Borchers (strip interior_le punctured_le)
open StressTensor.IsingIII.RadialSpin.Intrinsic
open StressTensor.IsingIII.OPE.Buffered
open StressTensor.IsingIII.DoubleCone (k Vh euclideanScale)
open scoped Real ComplexConjugate

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}
variable (h : IsMagneticCFTLimit ν z μ R Δ) {x y : GNS.space R}

include h

namespace Core

theorem admits_point {n : ℕ} {X : Config 2 n} (hX : X ∈ kjBox n)
    (he : ∀ Z ∈ kjBox n,
      ⟪x, Magnetic.vector h (turn ∘ Z)⟫_ℂ = ⟪y, Magnetic.vector h Z⟫_ℂ) :
    Admits (standard (standard_right h).1 (standard_right h).2) x y (Magnetic.vector h X) := by
  let S := standard (standard_right h).1 (standard_right h).2
  have hd : Differentiable ℂ (fun z : ℂ => z / 2) := differentiable_id.div_const 2
  have hm : Set.MapsTo (fun z : ℂ => z / 2) strip band := fun _ hz => half_mem hz
  have hu := point_analytic h hX x
  have hb (t : ℝ) :
      point h X ((t : ℂ) / 2) = Modular.motion S (t / 2) (Magnetic.vector h X) := by
    rw [motion_eq h (standard_right h), ← point_real h hX, Complex.ofReal_div, Complex.ofReal_ofNat]
  refine ⟨fun z => ⟪x, point h X (z / 2)⟫_ℂ, ?_, ?_, ?_, ?_, ?_⟩
  · exact hu.differentiableOn.comp hd.differentiableOn
      (fun _ hz => hm (punctured_le (interior_le hz)))
  · exact hu.continuousOn.comp hd.continuous.continuousOn hm
  · obtain ⟨C,hC⟩ := point_bound h hX
    exact ⟨‖x‖ * C, fun z hz => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hC _ (hm hz)) (norm_nonneg _))⟩
  · intro t
    rw [hb]
  · intro t
    rw [half_top, point_top h hX he, Complex.ofReal_div, Complex.ofReal_ofNat, hb]

/-- A total open patch is enough to recover the domain without any
prior domain assumption on either vector in the pairing. -/
theorem graph_of_patch (he : ∀ n, ∀ X ∈ kjBox n,
    ⟪x, Magnetic.vector h (turn ∘ X)⟫_ℂ = ⟪y, Magnetic.vector h X⟫_ℂ) : E R x y := by
  have hv := DoubleCone.total_of_patch h
    (fun i : Σ n, ↥(kjBox n) => Magnetic.vector h i.2.val)
    kjBox isOpen_kjBox kjBox_nonempty (fun _ _ hX => kjBox_ordered hX)
    (fun n X hX => ⟨⟨n, X, hX⟩, 1, (one_smul ℂ _).symm⟩)
  exact graph_of_total (standard_right h) hv (fun i => admits_point h i.2.property (he i.1))

end Core

variable {a : ℕ → ℝ} (p : NormalizationTest) (ha : IsVanishingMesh a)
    {u : Sphere (Probe.law μ p)} {ξ : GNS.space R}

/-- All unscaled exterior pairings characterize the graph. The reverse
direction also proves that the given physical vector is in the domain. -/
theorem pairing_exterior_iff :
    E R (Vh h ξ) (toPhysical h p ha u) ↔ ∀ n, ∀ Y ∈ RadialSpin.Intrinsic.box n,
      ⟪embed (exterior h p ha Y), u⟫_ℂ =
        ⟪Magnetic.vector h (fun i => Wick.timeMirror.motion (Y i)), ξ⟫_ℂ := by
  refine ⟨fun hg _ _ hY => pairing_exterior_one h p ha hg hY, fun he => ?_⟩
  apply Core.graph_of_patch h
  intro n X hX
  have hk : Magnetic.Ordered X := kjBox_ordered hX
  have hq := turn_vector h hk (kjBox_space hX).1 (kjBox_space hX).2
  obtain ⟨Y, hY, rfl⟩ := hX
  let w := ∏ i, euclideanScale (Y i) ^ Δ
  have hw : w ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    refine (Real.rpow_pos_of_pos (DoubleCone.euclideanScale_pos ?_) Δ).ne'
    intro hi
    have ho := box_radius hY i
    rw [hi, DoubleCone.radius_ex] at ho
    exact lt_irrefl _ ho
  have hv := toPhysical_exterior h p ha (box_injective hY) (box_radius hY) hk
  have hu : E R (toPhysical h p ha (embed (exterior h p ha Y)))
      (Vh h (Magnetic.vector h (fun i => Wick.timeMirror.motion (Y i)))) := by
    simpa only [inv_one, one_smul] using turn_exterior h p ha hY zero_lt_one le_rfl
  rw [hv] at hu
  have hq' := Graph.smul hq (w : ℂ)
  rw [Complex.coe_smul, Complex.coe_smul] at hq'
  have hval := hq'.unique hu
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hw)
  rw [← inner_smul_right, ← inner_smul_right, Complex.coe_smul, Complex.coe_smul,
    hval, ← hv, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
  exact (inner_conj_symm (𝕜 := ℂ) ξ _).symm.trans
    ((congrArg (starRingEnd ℂ) (he n Y hY).symm).trans (inner_conj_symm u _))

theorem toSphere_graph_iff :
    (ξ, u) ∈ (toSphere h p ha).graph ↔ ∀ n, ∀ Y ∈ RadialSpin.Intrinsic.box n,
      ⟪embed (exterior h p ha Y), u⟫_ℂ =
        ⟪Magnetic.vector h (fun i => Wick.timeMirror.motion (Y i)), ξ⟫_ℂ :=
  (toSphere_graph h p ha).trans (pairing_exterior_iff h p ha)

end StressTensor.IsingIII.QuarterTurn
end
