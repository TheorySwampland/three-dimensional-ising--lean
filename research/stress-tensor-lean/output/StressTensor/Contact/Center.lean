module

public import StressTensor.Contact.Matrix
public import StressTensor.Contact.Comparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pass from packet estimates to every compact trace-free matrix field
at all lattice centers. The number of centers exactly cancels the
factor of a³ in the per-center estimates. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Unit (Cell Channel Approximation)
open StressTensor.Mirror (Character Frame)
open StressTensor.Agreement
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {p : Filter ℝ} {F G : Score} {u v : Cutoff} {R M θ l ω δ τ d : ℝ}
    {P : Tensor → Cell} {m : ℕ} {H : Point 2 → Tensor} {f : Fin m → RealTest}
    {μ : FieldLaw} {W : WightmanFamily 2} {Δ : ℝ} {o : Origin ν}

def scoreWindow (ν : CriticalState) (z : ℝ → NormalizationFactor) (F : Score)
    (H : Point 2 → Tensor) (f : Fin m → RealTest) (R a : ℝ) (t : ℕ) :=
  ∑ x ∈ physicalBox R a, readingCut ν (F (H (latticePoint a x)) a⁻¹)
    (translatedWeight z f a x) (outerSize R a) t

theorem MatrixSmall.sum (hc : MatrixSmall ν z F G u v p) (hw : TestBound H f R M)
    (hH : IsTensorTest H) (ht : ∀ x, (H x).trace = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in p, ∀ᶠ a in 𝓝[>] (0:ℝ),
      |scoreWindow ν z F H f R a (u ρ a) - scoreWindow ν z G H f R a (v ρ a)| ≤ ε := by
  have hr := hw.radius
  have hr' := zero_lt_one.trans_le hr
  let e := ε / (2*R+1)^3
  have he : 0 < e := by unfold e; positivity
  filter_upwards [hc m (L := 2*R+1) (by linarith only [hr]) hw.constant e he] with ρ hρ
  filter_upwards [self_mem_nhdsWithin,mesh_zero.eventually_le_const zero_lt_one,hρ] with a ha ha' hh
  change 0 < a at ha
  obtain ⟨hn,hn'⟩ := outerSize_bound ha ha' hr
  rw [scoreWindow,scoreWindow,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ physicalBox R a, e*a^3 := by
      refine Finset.sum_le_sum fun x _ => ?_
      exact hh _ hn hn' _ (translated_packet z x ha hw) _ (hw.tensor _) (hH.2.1 _) (ht _)
    _ = e * (((physicalBox R a).card:ℝ) * a^3) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      ring
    _ ≤ e * (2*R+1)^3 := mul_le_mul_of_nonneg_left (physical_box_volume ha ha' hr'.le) he.le
    _ = ε := div_mul_cancel₀ _ (by positivity)

def AffineRemoval (ν : CriticalState) (z : ℝ → NormalizationFactor) (P : Tensor → Cell) : Prop :=
  ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ H : Point 2 → Tensor, IsTensorTest H → (∀ x, (H x).trace = 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ a in 𝓝[>] (0:ℝ),
        |affineCut ν z P H f 0 a - affineCut ν z P H f ρ a| ≤ ε

theorem affine_removal (h : IsMagneticCFTLimit ν z μ W Δ) (hb : PredictionBound ν ℓ)
    (hr : Unit.Regime l ω δ τ) (hp : ∀ j : Channel, (P j.polarization).Size ν l ω)
    (hv : Cell.Covariant P) (k : Channel → Frame)
    (hk : ∀ j S, Character (k j) ((P j.polarization).value S))
    (hc : ∀ j : Channel, Controlled ν (P j.polarization) θ) (hθ : θ < o.exponent) :
    AffineRemoval ν z P := by
  intro m f hf H hH ht ε hε
  obtain ⟨R,M,hw⟩ := test_bound hH hf
  have hs := matrix_small (cell_score hv) (cell_score hv)
    (fun j => slot_removal h hb hr (hp j) (hk j) (hc j) hθ)
  filter_upwards [hs.sum hw hH ht hε] with ρ hρ
  filter_upwards [self_mem_nhdsWithin,hρ] with a ha he
  rw [affine_sum ν z hv ha hw,affine_sum ν z hv ha hw,zero_div,Nat.ceil_zero]
  exact he

theorem affine_comparison (h : IsMagneticCFTLimit ν z μ W Δ)
    (hb : PredictionBound ν ℓ) (hd : 0 < d) (hc : Approximation ν P ℓ d)
    (hr : Unit.Regime l ω δ τ) (hp : ∀ j : Channel, (P j.polarization).Size ν l ω)
    (hv : Cell.Covariant P) (hH : IsTensorTest H) (ht : ∀ x, (H x).trace = 0)
    (hf : IsCompactFamily f) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun a => (∫ p, cutStep ν z ℓ H f ρ a p) - affineCut ν z P H f ρ a)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨R,M,hw⟩ := test_bound hH hf
  have hρ' : ∀ᶠ t in pure ρ, 0 < t := by simpa using hρ
  have hs := matrix_small (cell_score hv) (template_score ℓ)
    (fun j => slot_comparison h hb hd hc hr (hp j) (channel_test j).1 (channel_test j).2 hρ')
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := eventually_pure.mp (hs.sum hw hH ht (half_pos hε))
  filter_upwards [self_mem_nhdsWithin,he] with a ha hh
  rw [Real.dist_eq,sub_zero,abs_sub_comm,affine_sum ν z hv ha hw,template_sum ν z ℓ ha hH hf hw]
  exact hh.trans_lt (half_lt_self hε)

end StressTensor.Contact
end
