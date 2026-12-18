module

public import StressTensor.Contact.Dyadic
public import UniqueCFT.Lattice.Report.Response.Principal
import UniqueCFT.Lattice.Signed.Proof
import UniqueCFT.Lattice.Mixing.Parity

/-! Fix a common signed estimate before choosing a family of tests or
a cell width. The same exponent therefore applies to a one-ring template,
an affine cell, and an odd local reading with a single nearby spin. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open MeasureTheory UniqueCFT.Mixing UniqueCFT.Report.Response
open QFTModel.Ising3D
open UniqueCFT.Report.Spatial (Cube)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

structure Origin (ν : CriticalState) where
  L : Functional
  K : ℝ
  magnetic : Magnetic ν L K
  b : ℕ
  C : ℝ
  ζ : ℝ
  aspect : 2 ≤ b
  positive : 0 < C
  gain : 0 < ζ
  signed : Principal ν L b C ζ

namespace Origin

variable {ν : CriticalState} {F H : Observable} {S T : Finset Site} {t l : ℕ}

theorem exists_origin (ν : CriticalState) : Nonempty (Origin ν) := by
  obtain ⟨L,K,hL⟩ := exists_magnetic ν
  obtain ⟨b,C,ζ,hb,hc,hζ,h⟩ := hL.principal (signedDeterminant ν)
  exact ⟨⟨L,K,hL,b,C,ζ,hb,hc,hζ,h⟩⟩

variable (h : Origin ν)

def exponent := min h.ζ (1/4:ℝ)

theorem exponent_pos : 0 < h.exponent := lt_min h.gain (by norm_num)

theorem cancellation (hf : SpinLocal S F) (he : ∀ σ, F (fun i => !(σ i)) = -F σ)
    (a : Cube) (ho : ∀ σ, F (σ ∘ a.site) = -F σ) :
    (∫ σ, F σ ∂ν.val.toMeasure) = 0 ∧ h.L F = 0 := by
  have hu := hf.integral_reversal ν
  simp only [he,integral_neg] at hu
  exact ⟨eq_zero_of_neg_eq hu,charge_zero_of_odd h.magnetic (signedDeterminant ν) a hf ho⟩

theorem pair (hf : SpinLocal (box t) F)
    (hcancel : (∫ σ, F σ ∂ν.val.toMeasure) = 0 ∧ h.L F = 0)
    (ht : 0 < t) (hl : h.b*t ≤ l) (hH : SpinLocal T H)
    (hfar : ∀ i ∈ T, l ≤ latticeRadius i) :
    |∫ σ, F σ * H σ ∂ν.val.toMeasure| ≤
      h.C * ((t:ℝ)/l)^h.ζ * (arm ν l / arm ν t) * size ν F * size ν H := by
  simpa only [spinCov,hcancel.1,hcancel.2,zero_mul,sub_zero] using
    h.signed t l ht hl T hfar F H hf hH

theorem signed_template : SignedNear ν h.b h.C h.ζ := by
  intro r R s hr hs hR U V hu hu' hv W H hW hH hw ho ℓ A
  have hp := prediction_support ν ℓ A s hr hs
  have he := h.pair (hp.mul (hW.mono hu'))
    ⟨prediction_mean_zero ν ℓ A hu hW ho,
      prediction_charge_zero h.magnetic (signedDeterminant ν) ℓ A hu hW hw⟩ hr hR hH hv
  have hb := h.aspect
  have hR' := hs.trans ((Nat.le_mul_of_pos_left r (by omega : 0 < h.b)).trans hR)
  have hext : ∀ i ∈ U ∪ V, s ≤ latticeRadius i := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · exact hu i hi
    exact hR'.trans (hv i hi)
  simp only [mul_assoc] at he ⊢
  rw [prediction_transfer ν ℓ A s hext (hW.product hH)] at he
  exact he

/-- Choose the field constants with the signed exponent already fixed. -/
def attach {ℓ : ℝ × ℝ} {m : ℕ} {R M : ℝ} (c : Control ν ℓ m R M) :
    Control ν ℓ m R M :=
  {c with
    b := h.b
    aspect := h.aspect
    C := h.C
    Cpos := h.positive
    ζ := h.ζ
    zeta := h.gain
    signed := h.signed_template}

end Origin
end StressTensor.Contact
end
