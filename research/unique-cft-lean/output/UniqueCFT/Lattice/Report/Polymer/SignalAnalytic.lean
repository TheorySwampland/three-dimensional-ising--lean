module

public import UniqueCFT.Lattice.Report.Polymer.Signal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A nonvanishing finite hidden partition is enough for local
holomorphy of the displayed likelihood ratio. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E}

theorem Density.mass_analytic {A : Type} {H : Site → Type} [∀ i, Fintype (H i)]
    {w : E → Density A H} (hw : ∀ x y, AnalyticAt ℂ (fun u => w u x y) z)
    (I : Finset Site) (x : Site → A) (y : HiddenState H) :
    AnalyticAt ℂ (fun u => (w u).mass I x y) z := by
  unfold Density.mass total
  exact Finset.analyticAt_fun_sum _ fun _ _ => hw _ _

namespace Frame

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n j : ℕ} {w : Radial.Weight} {a : P.menu.A}
    {D : Radial.Step P n w a} (F : Frame D s)
    {f : E → (Site → P.menu.A) → ℂ} {g : E → Recipe P.menu.A n}

theorem model_analytic (hf : ∀ y, AnalyticAt ℂ (fun u => f u y) z)
    (hg : ∀ t b, AnalyticAt ℂ (fun u => g u t b) z) (j : ℕ)
    (x : Site → P.menu.A) (y : Cells P.menu.A s n) :
    AnalyticAt ℂ (fun u => F.model j (f u) (g u) x y) z := by
  simp only [model, shiftWeight, Pi.mul_apply, scoreDelta, score, increment,
    Gate.readings, recipeDelta]
  refine analyticAt_const.mul (AnalyticAt.mul ?_ ?_)
  · exact (Finset.analyticAt_fun_sum _ fun _ _ => (hf _).sub (hf _)).cexp'
  · exact (Finset.analyticAt_fun_sum _ fun _ _ => (hg _ _).sub analyticAt_const).cexp'

theorem output_analytic (hf : ∀ y, AnalyticAt ℂ (fun u => f u y) z)
    (hg : ∀ t b, AnalyticAt ℂ (fun u => g u t b) z)
    (hl : (F.model j (f z) (g z)).Live (box j)) (x : Site → P.menu.A) :
    AnalyticAt ℂ (fun u => F.atOrigin j (f u) (g u) x) z := by
  have hm := Density.mass_analytic (w := fun u => F.model j (f u) (g u))
    (F.model_analytic hf hg j)
  unfold atOrigin output Density.observation Density.field tag
  refine Finset.analyticAt_fun_sum _ fun _ _ => AnalyticAt.mul ?_ ?_
  · exact (hm _ _ _).div (hm _ _ _) (hl _ _)
  · exact ((hg _ _).sub (hg _ _)).cexp'

end Frame
end UniqueCFT.Report.Polymer
end
