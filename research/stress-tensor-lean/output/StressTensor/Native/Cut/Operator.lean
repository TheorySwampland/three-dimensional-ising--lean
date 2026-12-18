module

public import StressTensor.Native.Cut.Stage

/-! A single tensor source gives an exterior operator at each fixed
coarse ratio. A uniform scalar estimate at the lattice level passes to
these operators, without assuming uniform variance of the sources. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Cut

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open MeasureTheory StressTensor.Affine
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} {ρ : RealTest} {R M : ℝ} {s : ℕ} {A : Tensor}

open StressTensor.Native.Fourier
open UniqueCFT.Transfer UniqueCFT.Coupling
open QFTInfra.WightmanAxiom (WightmanFamily)

variable {z : ℝ → NormalizationFactor} {W : WightmanFamily 2} {η : FieldLaw}
    {E : ExteriorForm η} {l : Values} {K : ℝ} {d : Stage}

theorem Stage.Moments.bound (h : d.Moments ν z ρ l)
    (hlim : IsMagneticCFTLimit ν z μ W Δ) (hl : IsFullScalingLimit ν p η)
    (hs : IsScaleCovariant η Δ) (hE : Matches E (rescale (Joint.probeScale μ p)⁻¹ l))
    (hm : MassBound ν A) (hK : 0 ≤ K)
    (hb : ∀ᶠ n in atTop, Bound ν ρ A (d.R n) (d.s n) d.M K) :
    ‖E.eval A‖ ≤ K := by
  obtain ⟨t,ht,⟨w⟩⟩ := exists_realization (ν := ν)
    (hl.isSubsequentialScalingLimit d.vanishes)
  obtain ⟨B,hB⟩ := d.bounded ρ hm
  have hT := ht.tendsto_atTop
  have he := hT.eventually hB
  obtain ⟨k,x,hk,_,hw⟩ := Fourier.extract w he
  have hL := hk.tendsto_atTop
  have hx := (((h.original A).comp hT).comp hL).represents
    hlim (w.comp hL) (hL.eventually he) hw
  refine exterior_bound (hE.eval_eq (A := A) hx) hK ?_
  have he' : ∀ᶠ j in atTop,
      ‖source ν ρ ((d.mesh ∘ t ∘ k) j)⁻¹ (d.s (t (k j))) d.M A‖ ≤ B := by
    simpa only [Stage.input,Stage.mesh,Function.comp_apply,inv_inv] using hL.eventually he
  have ht' : ∀ᶠ j in atTop,
      (d.s (t (k j)):ℝ) * d.M ≤ ((d.mesh ∘ t ∘ k) j)⁻¹ / 16 := by
    simpa only [Stage.mesh,Function.comp_apply,inv_inv] using hL.eventually (hT.eventually d.fits)
  have hb' : ∀ᶠ j in atTop, Bound ν ρ A ((d.mesh ∘ t ∘ k) j)⁻¹ (d.s (t (k j))) d.M K := by
    simpa only [Stage.mesh,Function.comp_apply,inv_inv] using hL.eventually (hT.eventually hb)
  apply projection_bound (s := d.s ∘ t ∘ k) (M := fun _ => d.M) (w.comp hL)
    hs he' (Eventually.of_forall fun _ => le_trans (by norm_num) d.cutoff) ht' hK hb'
  simpa only [Stage.input,Stage.mesh,Function.comp_apply,inv_inv] using! hw

variable {κ ω : ℝ}

theorem uniform (hlim : IsMagneticCFTLimit ν z μ W Δ) (hl : IsFullScalingLimit ν p η)
    (hs : IsScaleCovariant η Δ) {d : ℕ → Stage} {l : ℕ → Values} {E : ℕ → ExteriorForm η}
    (hδ : Tendsto (fun j => (d j).δ) atTop (𝓝[>] 0))
    (hω : 0 < ω) (hM : ∀ j, (d j).δ^(-ω) ≤ (d j).M)
    (h : ∀ j, (d j).Moments ν z ρ (l j))
    (hE : ∀ j, Matches (E j) (rescale (Joint.probeScale μ p)⁻¹ (l j)))
    (hm : MassBound ν A) (hκ : 0 < κ) (hu : BoundedCut ν ρ A κ) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ‖(E j).eval A‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := hu.fixed hκ hω
  refine ⟨C,?_⟩
  filter_upwards [hδ.eventually hb] with j hj
  exact (h j).bound hlim hl hs (hE j) hm hC.le
    (hj (hM j) (d j).margin (d j).grow (d j).wide (d j).odd (d j).ratio)

end StressTensor.Native.Cut
end
