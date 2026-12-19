module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Test
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Complex.Coordinates
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Total.Basic
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Assembly.Main
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Box.Main
import StressTensor.IsingIII.RadialSpin.Intrinsic.Shift.Main
import StressTensor.IsingIII.RadialSpin.Intrinsic.Motion.Main

/-! Recover conservation and rotation covariance of both real components
from local scalar identities. A translated exterior reading differentiates
to the positive radial descendant on the actual normalized sphere. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped InnerProductSpace Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)

local notation "limitLaw" => IsFullScalingLimit.isSubsequentialScalingLimit (Probe.full h p) ha
local notation "scaleLaw" => Probe.scale h p
local notation "law" => Probe.law η p

def Reads (F : Observation) (w : Fin 3 → Fin 3 → Sphere law) : Prop :=
  ∀ n, ∀ Y ∈ box n, ∀ i j, ⟪embed (exterior h p ha Y), w i j⟫_ℂ = F i j Y

private theorem reading_differentiable {n : ℕ} {Y : Config 2 n} (hy : Y ∈ box n)
    (k : Fin 3) {x : Sphere law} (hx : Energy scaleLaw 3 x)
    (f : Config 2 n → ℂ)
    (hf : ∀ Z ∈ box n, ⟪embed (exterior h p ha Z), x⟫_ℂ = f Z) :
    DifferentiableAt ℝ (fun t : ℝ => f (fun b => Y b - t • axis k)) 0 := by
  have h₁ := exterior_deriv h p ha (box_injective hy) (box_radius hy) hx.1 (axis k)
  have h₂ := exterior_deriv h p ha (box_injective hy) (box_radius hy) hx.2 (axis k)
  have hd := h₁.ofReal_comp.fun_add (h₂.ofReal_comp.const_mul Complex.I)
  apply hd.differentiableAt.congr_of_eventuallyEq
  filter_upwards [box_shift hy k] with t ht
  exact (hf _ ht).symm.trans (embed_pair _ _)

private theorem coordinate_conserved {F : Observation}
    {w : Fin 3 → Fin 3 → Sphere (Probe.law η p)} (hr : Reads h p ha F w)
    (he : ∀ i j, Energy scaleLaw 3 (w i j)) (ht : Total h p ha) (hf : ScalarLaw box F)
    (P : ℂ →L[ℝ] ℝ) (q : Sphere law →L[ℝ] Space law)
    (hq : ∀ v x, P ⟪embed v, x⟫_ℂ = ⟪v, q x⟫_ℝ)
    (hm : ∀ i j, Mode scaleLaw 3 (q (w i j))) :
    ConservedTensor limitLaw scaleLaw (assemble (fun i j => q (w i j))) := by
  have hread {n : ℕ} {Y : Config 2 n} (hy : Y ∈ box n) (i j) :
      ⟪exterior h p ha Y, q (w i j)⟫_ℝ = P (F i j Y) := by
    rw [← hq, hr _ _ hy]
  refine conserved_of_entries limitLaw (Probe.conformal h p) (outer h p ha) ht _ hm ?_ ?_ ?_ ?_
  · rintro ⟨n, Y, hy⟩ i j
    change ⟪exterior h p ha Y, q (w i j)⟫_ℝ = ⟪exterior h p ha Y, q (w j i)⟫_ℝ
    rw [hread hy, hread hy, hf.symmetric _ _ hy]
  · rintro ⟨n, Y, hy⟩
    change (∑ i, ⟪exterior h p ha Y, q (w i i)⟫_ℝ) = 0
    simp only [hread hy, ← map_sum, hf.trace n Y hy, map_zero]
  · rintro ⟨n, Y, hy⟩ i j hij
    filter_upwards [box_turn hy i j, hf.rotate n Y hy i j hij] with t ht' hrot k l
    change ⟪exterior h p ha Y, q (w k l)⟫_ℝ = ∑ r, ∑ s,
      (Primary.Frame.rotation i j t r k * Primary.Frame.rotation i j t s l) *
        ⟪turn limitLaw i j t (exterior h p ha Y), q (w r s)⟫_ℝ
    rw [hread hy, hrot k l, map_sum]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro s _
    rw [← exterior_turn h p ha (box_injective hy) (box_radius hy), hread ht',
      ← Complex.real_smul, map_smul, smul_eq_mul]
  rintro ⟨n, Y, hy⟩ j
  have hd (i : Fin 3) :
      ⟪exterior h p ha Y, descendant limitLaw scaleLaw 3 (axis i) (q (w i j))⟫_ℝ =
        P (deriv (fun t : ℝ => F i j (fun b => Y b - t • axis i)) 0) := by
    have h₁ := (reading_differentiable h p ha hy i (he i j)
      (@F n i j) (fun Z hz => hr n Z hz i j)).hasDerivAt
    apply (exterior_deriv h p ha (box_injective hy) (box_radius hy) (hm i j) (axis i)).unique
    refine (P.hasFDerivAt.comp_hasDerivAt 0 h₁).congr_of_eventuallyEq ?_
    filter_upwards [box_shift hy i] with t ht'
    exact hread ht' i j
  simp only [outer, hd, ← map_sum, hf.divergence n Y hy j, map_zero]

theorem Reads.conserved {F : Observation}
    {w : Fin 3 → Fin 3 → Sphere (Probe.law η p)} (hr : Reads h p ha F w) (he : ∀ i j, Energy scaleLaw 3 (w i j))
    (ht : Total h p ha) (hf : ScalarLaw box F) :
    ConservedTensor limitLaw scaleLaw (assemble (fun i j => re (w i j))) ∧
    ConservedTensor limitLaw scaleLaw (assemble (fun i j => im (w i j))) :=
  ⟨coordinate_conserved h p ha hr he ht hf Complex.reCLM re embed_pair_re (fun i j => (he i j).1),
    coordinate_conserved h p ha hr he ht hf Complex.imCLM im embed_pair_im (fun i j => (he i j).2)⟩

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
