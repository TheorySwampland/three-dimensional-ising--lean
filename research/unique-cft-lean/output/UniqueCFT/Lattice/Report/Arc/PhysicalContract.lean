module

public import UniqueCFT.Lattice.Report.Arc.Stationary
public import UniqueCFT.Lattice.Report.Speed.InputShift
public import UniqueCFT.Lattice.Report.ReverseContract
import Mathlib.Tactic.Positivity

/-! The uniform microscopic contraction modulo constants passes to
each closed-domain step with the stated strict gain bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Radial Null Filter
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a} {u : Space P.menu.A}
    {B C : ℝ}

private theorem input_estimate (hu : u ∈ D.inputs) (hb : |D.gain u| < B)
    {F : Space P.menu.A → ℝ} (hf : ContinuousOn F D.inputs)
    (he : ∀ {s} {W : Allowed P s} {Y : Allowed P (s*n)}, D.Realized W Y →
      |D.gain (W.radial w a)| ≤ B → F (W.radial w a) ≤ C) : F u ≤ C := by
  let cut := fun v => max (B - |D.gain v|) 0
  have hc : Continuous cut := (continuous_const.sub
    ((continuous_iff_continuousAt.mpr fun v => (D.analytic v).continuousAt).abs)).max
      continuous_const
  have h : cut u * max (F u - C) 0 = 0 := by
    have hmax : ContinuousOn (fun v => max (F v - C) 0) D.inputs :=
      (hf.sub (continuousOn_const (c := C))).sup (continuousOn_const (c := (0:ℝ)))
    refine D.inputs_eq hu (hc.continuousOn.mul hmax) continuousOn_const ?_
    intro s W Y hy
    rw [Pi.mul_apply]
    rcases le_total |D.gain (W.radial w a)| B with h|h
    · rw [max_eq_right (sub_nonpos.mpr (he hy h)),mul_zero]
    rw [show cut (W.radial w a) = 0 from max_eq_right (sub_nonpos.mpr h),zero_mul]
  have hpos : 0 < cut u := lt_of_lt_of_le (sub_pos.mpr hb) (le_max_left _ _)
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq ((mul_eq_zero.mp h).resolve_left hpos.ne'))

theorem eventual_contract (P : Protocol ν p) (w : Weight) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ {a : P.menu.A} (D : Step P n w a) {u : Space P.menu.A},
      u ∈ D.inputs → |D.gain u| < B*n → ∀ (R : Module.End ℝ ↥(localized P.menu.A)),
      (∀ f, (R f).val = D.reverse u f.val) → HalfContract w R := by
  filter_upwards [P.reverse_contracts w hB (show (0:ℝ)<1/2 by norm_num)]
    with n hn a D u hu hb R hR f hf z
  have h₁ : BoxBound w 1 f.val :=
    ⟨zero_le_one,hf.size,fun m x y hxy => by rw [one_mul]; exact hf.localize m x y hxy⟩
  let E := fun v x => (D.reverse v f.val x - D.reverse v f.val z) / (1/2:ℝ)
  have hE (x) : ContinuousOn (fun v => E v x) D.inputs :=
    ((D.reverse_continuous x h₁).sub (D.reverse_continuous z h₁)).div_const _
  have hv {s} {W : Allowed P s} {Y : Allowed P (s*n)} (hy : D.Realized W Y)
      (he : |D.gain (W.radial w a)| ≤ B*n) : BoxUnit w (E (W.radial w a)) := by
    have h := hn D.positive _ he s W Y hy.1 a f.val hf z
    simp only [E,hy.reverse_eq _ h₁]
    rwa [hy.2] at h
  rw [hR]
  refine ⟨fun x => input_estimate hu hb (hE x).abs (fun hy he => (hv hy he).size x),?_⟩
  exact fun m x y hxy => input_estimate hu hb ((hE x).sub (hE y)).abs
    (fun hy he => (hv hy he).localize m x y hxy)

end UniqueCFT.Report.Arc
end
