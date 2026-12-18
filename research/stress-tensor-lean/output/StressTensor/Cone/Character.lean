module

public import StressTensor.Cone.Projection
public import StressTensor.ParityBridge.Selection

/-! The interior word and all positive insertions have the required
character under spin reversal and the coordinate mirrors. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open MeasureTheory Filter UniqueCFT.Radial StressTensor.ParityBridge
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {hμ : IsSubsequentialScalingLimit ν p a μ}
    {F G : TemperedField → ℝ} {x y : Ambient μ}

/-- The character of a multiplier, rather than that of a state. -/
structure Invariant (μ : FieldLaw) (F : TemperedField → ℝ) : Prop where
  flip : ∀ᵐ ω ∂μ.toMeasure, F (-ω) = F ω
  first : ∀ᵐ ω ∂μ.toMeasure, F ((mirror (axis 0)).sample ω) = F ω
  second : ∀ᵐ ω ∂μ.toMeasure, F ((mirror (axis 1)).sample ω) = F ω

theorem Invariant.mul (hF : Invariant μ F) (hG : Invariant μ G) :
    Invariant μ (fun ω => F ω * G ω) := by
  constructor
  · filter_upwards [hF.flip,hG.flip] with ω h k using congrArg₂ (· * ·) h k
  · filter_upwards [hF.first,hG.first] with ω h k using congrArg₂ (· * ·) h k
  · filter_upwards [hF.second,hG.second] with ω h k using congrArg₂ (· * ·) h k

theorem Invariant.map (hF : Invariant μ F) (g : ℝ → ℝ) :
    Invariant μ (fun ω => g (F ω)) :=
  ⟨hF.flip.mono (fun _ h => congrArg g h),hF.first.mono (fun _ h => congrArg g h),
    hF.second.mono (fun _ h => congrArg g h)⟩

private theorem odd_of_ae (hμ : IsSubsequentialScalingLimit ν p a μ) (v : Point 2)
    (hx : x =ᵐ[μ.toMeasure] F)
    (ho : ∀ᵐ ω ∂μ.toMeasure, F ((mirror v).sample ω) = -F ω) :
    reflectLp hμ v x = -x := by
  apply Lp.ext
  refine ((reflectLp_ae hμ v x).trans
    (((mirror v).preserving hμ).quasiMeasurePreserving.ae_eq_comp hx)).trans ?_
  filter_upwards [ho,hx,Lp.coeFn_neg x] with ω h k l
  exact h.trans ((congrArg Neg.neg k.symm).trans l.symm)

theorem character_of_ae (hμ : IsSubsequentialScalingLimit ν p a μ) (hx : x =ᵐ[μ.toMeasure] F)
    (he : ∀ᵐ ω ∂μ.toMeasure, F (-ω) = F ω)
    (h1 : ∀ᵐ ω ∂μ.toMeasure, F ((mirror (axis 0)).sample ω) = -F ω)
    (h2 : ∀ᵐ ω ∂μ.toMeasure, F ((mirror (axis 1)).sample ω) = -F ω) :
    Character hμ x := by
  refine ⟨Lp.ext ?_,odd_of_ae hμ _ hx h1,odd_of_ae hμ _ hx h2⟩
  exact ((spinLp_ae hμ x).trans ((neg_preserving hμ).quasiMeasurePreserving.ae_eq_comp hx)).trans
    (EventuallyEq.trans he hx.symm)

private theorem odd_ae {v : Point 2} (hx : reflectLp hμ v x = -x) :
    ∀ᵐ ω ∂μ.toMeasure, x ((mirror v).sample ω) = -x ω := by
  have he := reflectLp_ae hμ v x
  rw [hx] at he
  exact he.symm.trans (Lp.coeFn_neg x)

theorem Character.mul (hx : Character hμ x) (hf : Invariant μ F)
    (hy : y =ᵐ[μ.toMeasure] (fun ω => x ω * F ω)) : Character hμ y := by
  apply character_of_ae hμ hy
  · have he := spinLp_ae hμ x
    rw [hx.even] at he
    filter_upwards [he.symm,hf.flip] with ω h k using congrArg₂ (· * ·) h k
  · filter_upwards [odd_ae hx.first,hf.first] with ω h k
    rw [h,k,neg_mul]
  · filter_upwards [odd_ae hx.second,hf.second] with ω h k
    rw [h,k,neg_mul]

theorem character_of_word (hμ : IsSubsequentialScalingLimit ν p a μ)
    {n : ℕ} {c : Fin n → Fin 4} {f : Fin n → RealTest}
    (hx : x =ᵐ[μ.toMeasure] word c f)
    (h : parity c = first ∨ parity c = second) : Character hμ x :=
  character_of_ae hμ hx (.of_forall (word_neg h f)) (.of_forall (word_first h f))
    (.of_forall (word_second h f))

end StressTensor.Cone
end
