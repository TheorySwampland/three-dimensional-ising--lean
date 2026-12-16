module

public import UniqueCFT.Conformal.Magnetic.FixedPlane
public import UniqueCFT.Conformal.Magnetic.HeatError
public import UniqueCFT.Conformal.Magnetic.HeatStandard
public import UniqueCFT.Conformal.Transfer.HeatBound
public import UniqueCFT.Lattice.Signed.Proof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The lattice determinant gives a common real magnetic coefficient.
The reference radius is allowed to differ from the time width by any
fixed factor. Only the outer disk depends on the heat time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter Metric Transfer GNS.Spectrum GNS.Spectrum.Wick Entropy.Planar StripWindow.Interior
open Diamond.Domain.Magnetic.Plane (Profile positiveRadius positiveRadius_pos
  standardVector standardVector_eq)
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace

variable (P : Profile) {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : IsWightmanReconstruction μ R) {Y : ℝ → GNS.space R} {q : ℝ}

private theorem small_disk {d : ℝ} (hd : 0 < d) (b q : ℝ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, q*h ≤ d ∧ b*(6*(q*h)) < 7*d := by
  have ht : Tendsto (fun h : ℝ => q*h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul q
  have hu := (ht.const_mul 6).const_mul b
  rw [mul_zero, mul_zero] at hu
  exact (ht.eventually_le_const hd).and (hu.eventually_lt_const (by positivity))

theorem heat_leading (D : Records μ) (hq : 0 < q)
    (hb : ∀ ε : ℝ, 0 < ε → BoundedDerivative (GNS.vacuum R)
      (fun h => planeReading hμ hR D (ball 0 (q*h))) (fun h => Real.sqrt (radial K h)) Y ε)
    (hy : ∀ᶠ h : ℝ in 𝓝[>] 0, (planeConjugation μ).act (identification hμ hR (Y h)) =
      identification hμ hR (Y h)) :
    ∃ c : ℝ → ℝ, ∀ t : ℝ, 0 < t → Tendsto (fun h => (timeHeat R).T t (Y h) -
      c h • (timeHeat R).T t (standardVector P hμ hK hR (q*h))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨b,C,ζ,_,_,hz,H⟩ := exists_heat_bound ν (Mixing.signedDeterminant ν)
  obtain ⟨B,L,_,hB,hlim⟩ := (hb _ (half_pos hz)).fixed_plane (ν := ν) hy
  obtain ⟨W,_,hw⟩ := P.standardTrial_bound hμ hK
  let A h := windowTest P hμ (positiveRadius (q*h)) (positiveRadius_pos _)
  let c h := realCoefficient P hμ hK hR (positiveRadius (q*h)) (positiveRadius_pos _)
    (B h (GNS.vacuum R))
  have hB' : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ ‖B h‖ ∧
      ‖B h‖ ≤ L * Real.sqrt (radial K h) * h^(-(ζ/2)) * (1 + |Real.log h|) :=
    hB.mono fun _ h => ⟨norm_nonneg _, h.2.2.2.1⟩
  have hA : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ ‖A h‖ ∧ ‖A h‖ ≤ W * Real.sqrt (radial K (q*h)) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    have he : positiveRadius (q*h) = q*h := ite_eq_left (mul_pos hq hh)
    exact ⟨norm_nonneg _, (hw _ (positiveRadius_pos (q*h))).trans_eq (by rw [he])⟩
  refine ⟨c, fun t ht => ?_⟩
  let d := min 1 t / 14
  have hd : 0 < d := by unfold d; positivity
  have hd₁ : 7*d < 1 := by unfold d; linarith [min_le_left (1:ℝ) t]
  have hd₂ : 7*d < t := by unfold d; linarith [min_le_right (1:ℝ) t]
  have hv : Tendsto (fun h => (timeHeat R).T t (B h (GNS.vacuum R)) -
      c h • (timeHeat R).T t (standardVector P hμ hK hR (q*h))) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (heat_error hμ hK hq (half_lt_self hz) hd C ‖pivotTest P hμ‖ hB' hA)
    filter_upwards [hB, small_disk hd b q, self_mem_nhdsWithin] with h hbh hhd (hh : 0 < h)
    have hp := mul_pos hq hh
    have he : positiveRadius (q*h) = q*h := ite_eq_left hp
    obtain ⟨hm,_,he₀,_,hf⟩ := hbh
    simp only [A, c, he, standardVector_eq P hμ hK hR hp]
    exact H P hμ hK hR D hp _ hm he₀ hf hhd.1 hd₁ hd₂ hhd.2
  have ht' := ((timeHeat R).T t).continuous.tendsto 0 |>.comp hlim
  rw [map_zero] at ht'
  have hs := hv.sub ht'
  rw [sub_zero] at hs
  refine hs.congr fun h => ?_
  simp only [Function.comp_apply, map_sub, sub_sub_sub_cancel_left]

end UniqueCFT.Magnetic
end
