module

public import UniqueCFT.Conformal.Radial.MirrorSum
public import UniqueCFT.Lattice.Signed.LiftTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The central-inversion gain for spin-even lattice observables, with
the same physical radii and constants uniform in both observations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Gap

open MeasureTheory Mixing Signed Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le latticeRadius)

variable {ν : CriticalState} {r : ℕ} {T : Finset Site}
    {F H : SpinConfiguration → ℝ} {C : ℝ}

def SiteOdd (F : SpinConfiguration → ℝ) : Prop :=
  ∀ σ : SpinConfiguration, F (fun x => σ (-x)) = -F σ

theorem MirrorEstimate.central (h : MirrorEstimate ν r C H) (hc : 0 ≤ C)
    (hh : SpinLocal T H) (hf : SpinLocal (box r) F) (he : SpinEven F) (ho : SiteOdd F) :
    Pair ν.val.toMeasure (3*C) F H := by
  have h₀ := h.step hc hh hf he 0
  have h₁ := h.step hc hh (reflect_local hf 0) (he.reflect 0) 1
  have h₂ := h.step hc hh (reflect_local (reflect_local hf 0) 1) ((he.reflect 0).reflect 1) 2
  rw [reflect_size ν hf] at h₁
  rw [reflect_size ν (reflect_local hf 0),reflect_size ν hf,reflect_all,
    show (fun σ : SpinConfiguration => F (fun x => σ (-x))) = fun σ => -F σ from funext ho,
    show cov ν.val.toMeasure (fun σ => -F σ) H = -cov ν.val.toMeasure F H by
      simp only [cov,neg_mul,integral_neg]; ring] at h₂
  rw [Pair,abs_le]
  constructor <;> linarith only [(abs_le.mp h₀).1,(abs_le.mp h₀).2,
    (abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]

/-- The parameter j is zero for the full spin-even sector and one for
the sector odd under central spatial inversion. -/
theorem exists_mesh_bound (ν : CriticalState) :
    ∃ (b : ℕ) (C : ℝ), 2 ≤ b ∧ 0 < C ∧
      ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw} {K : CorrelationKernel} {Δ : ℝ},
      IsSubsequentialScalingLimit ν p a μ → IsScaleCovariant μ Δ →
      RepresentsSeparatedMoments μ K → ∀ {s R : ℝ}, 0 < s → 0 < R → (b : ℝ)*s < R →
      ∀ᶠ n in atTop, ∀ T : Finset Site,
        (∀ i ∈ T, outerRadius (a n) R ≤ latticeRadius i) →
      ∀ F H : SpinConfiguration → ℝ, SpinLocal (box (innerRadius (a n) s)) F →
        SpinLocal T H → SpinEven F → ∀ j : ℝ, (j = 0 ∨ (j = 1 ∧ SiteOdd F)) →
        Pair ν.val.toMeasure (C * (s/R) ^ (2*Δ+j)) F H := by
  obtain ⟨b,A,hb,hA,h⟩ := exists_physical_exterior ν
  refine ⟨b,3*A,hb,by positivity,?_⟩
  intro p a μ K Δ hμ hs hK s R h₁ h₂ hsep
  filter_upwards [h hμ hs hK h₁ h₂ hsep (tendsto_inner hμ.1 h₁) (tendsto_outer hμ.1 h₂)]
    with n hn
  intro T hT F H hf hh he j hj
  have hq := hn 0 (box (innerRadius (a n) s)) T
    (fun i hi => by simpa only [sub_zero] using mem_box_iff_latticeRadius_le.mp hi)
    (fun i hi => by simpa only [sub_zero] using hT i hi)
  rcases hj with rfl|⟨rfl,ho⟩
  · have hp : Pair ν.val.toMeasure (A * (s/R) ^ (2*Δ+0)) F H :=
      (spin_mixing_iff ν hf hh _).mp (hq F H hf hh he 0 (.inl rfl))
    exact hp.mono (mul_le_mul_of_nonneg_right (by linarith only [hA]) (by positivity))
  · have hm : MirrorEstimate ν (innerRadius (a n) s) (A * (s/R) ^ (2*Δ+1)) H := by
      intro G hG hGe i hi
      exact (spin_mixing_iff ν hG hh _).mp (hq G H hG hh hGe 1 (.inr ⟨rfl,i,hi⟩))
    rw [mul_assoc]
    exact hm.central (by positivity) hh hf he ho

end UniqueCFT.Radial.Gap
end
