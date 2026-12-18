module

public import StressTensor.Spin.Product.Shell
public import UniqueCFT.Lattice.Signed.Prediction

/-! One conditioning shell for every site of a displaced cell. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Shell

open MeasureTheory QFTModel.Ising3D UniqueCFT.Mixing
open UniqueCFT.Transfer (shell separates_shell)
open UniqueCFT.Report.Response (spin_local)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open IsingI.Harnack (radius_triangle radius_symm)

def pred (ν : CriticalState) (o : Site) (L : ℕ) (x : Site) : SpinConfiguration → ℝ :=
  recordPrediction ν.val {x} (shell o L) (fun σ => spinValue σ x)

theorem pred_local (ν : CriticalState) (o : Site) (L : ℕ) (x : Site) :
    SpinLocal (shell o L) (pred ν o L x) := recordPrediction_local _ _ _ _

theorem pred_center (ν : CriticalState) (o : Site) (L : ℕ) :
    pred ν o L o = Spin.predicted ν L o := rfl

variable {L r : ℕ} {W : Finset Site} {G : SpinConfiguration → ℝ} {o x : Site}

theorem pred_pair (ν : CriticalState) (x : Site) (hG : SpinLocal (shell o L) G) :
    (∫ σ, pred ν o L x σ * G σ ∂ν.val.toMeasure) =
      ∫ σ, spinValue σ x * G σ ∂ν.val.toMeasure :=
  recordPrediction_pair ν.val (spin_local x) hG

theorem pred_exterior (ν : CriticalState) (hx : latticeRadius (x - o) < L)
    (hw : ∀ w ∈ W, L ≤ latticeRadius (w - o)) (hG : SpinLocal W G) :
    (∫ σ, pred ν o L x σ * G σ ∂ν.val.toMeasure) =
      ∫ σ, spinValue σ x * G σ ∂ν.val.toMeasure :=
  recordPrediction_separated ν (separates_shell ν
    (fun y hy => by rw [Finset.mem_singleton.mp hy]; exact hx) hw) (spin_local x) hG

theorem pred_outer (ν : CriticalState) (hx : latticeRadius (x - o) ≤ r) (hr : r < L)
    (hw : ∀ w ∈ W, 2 * L ≤ latticeRadius (w - x)) (hG : SpinLocal W G) :
    (∫ σ, pred ν o L x σ * G σ ∂ν.val.toMeasure) =
      ∫ σ, spinValue σ x * G σ ∂ν.val.toMeasure := by
  refine pred_exterior ν (hx.trans_lt hr) (fun w h => ?_) hG
  have ha := radius_triangle w o x
  rw [radius_symm o x] at ha
  have hb := hw w h
  omega

end StressTensor.Affine.Shell
end
