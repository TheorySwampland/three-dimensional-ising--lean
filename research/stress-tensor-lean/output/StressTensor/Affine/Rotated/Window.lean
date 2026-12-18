module

public import StressTensor.Affine.Rotated.Error
public import StressTensor.Affine.Rotated.Average
public import StressTensor.Affine.Rotated.Index.Displacement
public import StressTensor.Affine.Exchange.Main

/-! Uniform orientation comparison on a common computation window.
The width ratio is one. The term with seven powers comes only from
recentering the finite affine velocity, before taking the local limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Response (size size_nonneg)
open Exchange

def budget (K C E B c J : ℝ) :=
  27*(2*K*C*allowance B) + 27*27*(3*C*E*pairConstant B c J)

variable {ν : CriticalState} {A : Tensor} {s b k : ℕ} {B c J R κ K C E p : ℝ}
    {ρ : RealTest} {G : Reading} {T : Finset Site}

theorem Frame.window (f : Rotated.Frame s) (h : Widths R s s) (a : Radius b R s k c)
    (gain : Gain ν b K p) (he : Exterior ν E R) (hE : 0 ≤ E)
    (hd : f.Decay ν A B)
    (hf : PairDistant ν A R s s c B (f.model h.odd.pos) (axes h.odd.pos le_rfl) .grid)
    (hj : f.Moving ν A R J κ) (hJ : 0 ≤ J) (hc : WindowBound ρ C)
    (hi : ∀ z ∈ tsupport (ρ : Point 2 → ℝ), ‖z‖ < 1/8)
    (hT : Outside R T) (hg : SpinLocal T G) :
    |f.full ν A ρ R G - Affine.full ν ρ A R s G| ≤
      budget K C E B c J * transient R s s (p-1) κ * size ν G := by
  have hK := gain.pos
  have hC := hc.nonneg
  have hG := size_nonneg ν G
  have hr := h.pos
  have := allowance_nonneg hd.nonneg
  have := pairConstant_nonneg hd.nonneg hJ c
  have := pairLoss_nonneg hr s s κ
  let V := 2*K*C*allowance B
  let W := 3*C*E*pairConstant B c J
  have hv : 0 ≤ V := by unfold V; positivity
  have hw : 0 ≤ W := by unfold W; positivity
  rw [f.full_sub ν A ρ h hi hg]
  have herr := f.average_le h (F := f.term ν A ρ R G) (H := f.retained ν ρ A R G k)
    (a := V * ((s:ℝ)/R)^(p+2) * size ν G) (b := W * pairLoss R s s κ * size ν G)
    (by positivity) (by positivity)
    (fun y => (f.retained_le hd h a gain hc hT hg y).trans_eq (by unfold V; ring))
    (fun _ hy _ hx => f.error_entry h a he hE hd hf hj hJ hc hi hT hg hy hx)
  obtain ⟨hp,hq,_⟩ := h.powers gain.upper κ
  have hp' := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 27*V)
  have hq' := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 27*27*W)
  have hs := mul_le_mul_of_nonneg_right (add_le_add hp' hq') hG
  refine herr.trans (le_trans (le_of_eq ?_) (hs.trans_eq ?_))
  · ring
  unfold budget V W
  ring

def FullComparison (ν : CriticalState) (ρ : RealTest) (A : Tensor) (ε η κ : ℝ) : Prop :=
  ∃ K c : ℝ, 0 ≤ K ∧ 0 < c ∧ ∀ᶠ s : ℕ in atTop, ∀ R : ℝ, Odd s →
    64*(s:ℝ) ≤ R → R/s ≤ (s:ℝ)^ε → (s:ℝ)/R ≤ c →
    ∀ (f : Rotated.Frame s) T, Outside R T → ∀ G, SpinLocal T G →
      |f.full ν A ρ R G - Affine.full ν ρ A R s G| ≤ K * transient R s s η κ * size ν G

theorem full_comparison (ν : CriticalState) (A : Tensor) (ρ : RealTest)
    (hi : ∀ z ∈ tsupport (ρ : Point 2 → ℝ), ‖z‖ < 1/8) :
    ∃ ε η κ : ℝ, 0 < ε ∧ 0 < η ∧ 0 < κ ∧ FullComparison ν ρ A ε η κ := by
  obtain ⟨b,K,p,gain⟩ := exists_gain ν
  obtain ⟨c,hc,periods⟩ := exists_radius b
  obtain ⟨B,hB,hl⟩ := frames ν A c hc
  obtain ⟨ε,κ,J,hε,hκ,hJ,hj⟩ := displacement_bound ν A
  obtain ⟨E,hE,he⟩ := exists_exterior ν
  obtain ⟨C,hw⟩ := inner_smooth hi
  have hp : 0 ≤ budget K C E B c J := by
    have := allowance_nonneg hB
    have := pairConstant_nonneg hB hJ c
    have := gain.pos
    have := hw.nonneg
    unfold budget
    positivity
  obtain ⟨r,hr⟩ := eventually_atTop.mp he
  refine ⟨ε,p-1,κ,hε,sub_pos.mpr gain.exponent,hκ,budget K C E B c J,c,hp,hc,?_⟩
  filter_upwards [hl,hj,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)]
    with s hl' hj' hs R ho hR hu ht f T hT G hg
  have w : Widths R s s := ⟨ho,ho,le_rfl,by omega,hR⟩
  obtain ⟨k,hk⟩ := periods w ht
  obtain ⟨hd,hf⟩ := hl' s ho.pos le_rfl (by omega) (f.model ho.pos) (axes ho.pos le_rfl) .grid
  have he' := hr R (by linarith [w.pos])
  exact f.window w hk gain he' hE.le hd (hf R hR) (hj' R hR hu f) hJ hw hi hT hg

end StressTensor.Affine.Rotated
end
